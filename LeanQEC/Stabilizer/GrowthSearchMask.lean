import LeanQEC.Stabilizer.GrowthSearchChecker

/-! Verified bit-mask operations for a future packed implementation of the
reference checker. These lemmas do not yet refine an entire search execution.
`BitVec n` is a bounded natural-number mask; no out-of-range bits are possible.
-/
namespace GrowthSearchMask

variable {n : ℕ}

def decode (bits : BitVec n) : Finset (Fin n) :=
  Finset.univ.filter (fun q => bits.getLsbD q.val = true)

@[simp] theorem mem_decode (bits : BitVec n) (q : Fin n) :
    q ∈ decode bits ↔ bits.getLsbD q.val = true := by simp [decode]

@[simp] theorem decode_zero : decode (0 : BitVec n) = ∅ := by
  ext q
  simp [decode]

theorem decode_or (a b : BitVec n) : decode (a ||| b) = decode a ∪ decode b := by
  ext q
  simp

theorem decode_and (a b : BitVec n) : decode (a &&& b) = decode a ∩ decode b := by
  ext q
  simp

theorem decode_xor (a b : BitVec n) :
    decode (a ^^^ b) = (decode a \ decode b) ∪ (decode b \ decode a) := by
  ext q
  simp only [mem_decode, BitVec.getLsbD_xor, Finset.mem_union, Finset.mem_sdiff]
  cases ha : a.getLsbD q.val <;> cases hb : b.getLsbD q.val <;> decide

/-- A single bit, indexed in the finite coordinate type. -/
def singleton (q : Fin n) : BitVec n := BitVec.ofNat n (2 ^ q.val)

theorem decode_singleton (q : Fin n) : decode (singleton q) = {q} := by
  ext i
  simp only [mem_decode, singleton, BitVec.getLsbD_ofNat, Nat.testBit_two_pow, Finset.mem_singleton]
  simp [i.isLt, Fin.ext_iff, eq_comm]

def addBit (q : Fin n) (bits : BitVec n) : BitVec n := bits ||| singleton q

theorem decode_insert (q : Fin n) (bits : BitVec n) :
    decode (addBit q bits) = insert q (decode bits) := by
  rw [addBit, decode_or, decode_singleton]
  ext i
  simp

/-- Natural-valued count avoids the modular result type of BitVec.cpop. -/
def count (bits : BitVec n) : ℕ := bits.cpopNatRec n 0

lemma cpopNatRec_eq (bits : BitVec n) (k acc : ℕ) :
    bits.cpopNatRec k acc = acc + ∑ i ∈ Finset.range k, (bits.getLsbD i).toNat := by
  induction k generalizing acc with
  | zero => simp [BitVec.cpopNatRec]
  | succ k ih =>
    rw [BitVec.cpopNatRec, ih, Finset.sum_range_succ]
    omega

theorem count_eq_card (bits : BitVec n) : count bits = (decode bits).card := by
  rw [count, cpopNatRec_eq, zero_add]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [decode, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro q _
  cases bits.getLsbD q.val <;> simp

theorem count_and (a b : BitVec n) : count (a &&& b) = (decode a ∩ decode b).card := by
  rw [count_eq_card, decode_and]

/-- Binary vector semantics of a packed support. -/
def vector (bits : BitVec n) : Fin n → ZMod 2 :=
  fun q => if bits.getLsbD q.val then 1 else 0

theorem row_sum_eq_count (row chosen : BitVec n) :
    (∑ q ∈ decode chosen, vector row q) = (count (row &&& chosen) : ZMod 2) := by
  rw [count_and]
  have hv : ∀ q, vector row q = if q ∈ decode row then (1 : ZMod 2) else 0 := by
    intro q
    simp [vector]
  simp_rw [hv]
  rw [← Finset.sum_filter]
  have he : (decode chosen).filter (fun q => q ∈ decode row) = decode row ∩ decode chosen := by
    ext q
    simp [and_comm]
  rw [he]
  simp

def oddOverlap (row chosen : BitVec n) : Bool := decide (count (row &&& chosen) % 2 ≠ 0)

theorem oddOverlap_correct (row chosen : BitVec n) :
    oddOverlap row chosen = decide (∑ q ∈ decode chosen, vector row q ≠ 0) := by
  rw [row_sum_eq_count]
  simp only [oddOverlap, Ne, ZMod.natCast_eq_zero_iff_even, even_iff_two_dvd,
    Nat.dvd_iff_mod_eq_zero]

structure PackedNode (n : ℕ) where
  chosen : BitVec n
  forbidden : BitVec n

def PackedNode.toNode (s : PackedNode n) : GrowthSearchChecker.Node (Fin n) :=
  ⟨decode s.chosen, decode s.forbidden⟩

def packedBranches (s : PackedNode n) : List (Fin n) → List (PackedNode n)
  | [] => []
  | q :: qs => ⟨addBit q s.chosen, s.forbidden⟩ ::
      packedBranches ⟨s.chosen, addBit q s.forbidden⟩ qs

theorem packedBranches_refines (s : PackedNode n) (qs : List (Fin n)) :
    (packedBranches s qs).map PackedNode.toNode =
      GrowthSearchChecker.branches s.toNode qs := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    simp [packedBranches, GrowthSearchChecker.branches, ih, PackedNode.toNode, decode_insert]

/-- Short-circuiting conjunction, carrying the visited-node total. -/
def allCount {α : Type*} (f : α → Bool × ℕ) : List α → Bool × ℕ
  | [] => (true, 0)
  | a :: rest =>
    let result := f a
    if result.1 then
      let tail := allCount f rest
      (tail.1, result.2 + tail.2)
    else (false, result.2)

theorem allCount_fst {α : Type*} (f : α → Bool × ℕ) (xs : List α) :
    (allCount f xs).1 = xs.all (fun a => (f a).1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : (f a).1 <;> simp [allCount, h, ih]

/-- Packed recursion with one counted node per entry, including pruning and
budget stops. Guard/choice refinement is supplied separately. -/
def run (prune halt : PackedNode n → Bool) (choices : PackedNode n → List (Fin n)) :
    ℕ → PackedNode n → Bool × ℕ
  | 0, s => (prune s, 1)
  | fuel + 1, s =>
    if prune s then (true, 1)
    else if halt s then (false, 1)
    else
      let result := allCount (run prune halt choices fuel) (packedBranches s (choices s))
      (result.1, result.2 + 1)

/-- Instrumentation and mask-state transitions preserve the reference Boolean.
This does not assert that arbitrary supplied callbacks implement its guards. -/
theorem run_refines
    (prune halt : PackedNode n → Bool) (choices : PackedNode n → List (Fin n))
    (refPrune refHalt : GrowthSearchChecker.Node (Fin n) → Bool)
    (refChoices : GrowthSearchChecker.Node (Fin n) → List (Fin n))
    (hp : ∀ s, prune s = refPrune s.toNode)
    (hh : ∀ s, halt s = refHalt s.toNode)
    (hc : ∀ s, choices s = refChoices s.toNode)
    (fuel : ℕ) (s : PackedNode n) :
    (run prune halt choices fuel s).1 =
      GrowthSearchChecker.excludes refPrune refHalt refChoices fuel s.toNode := by
  induction fuel generalizing s with
  | zero => exact hp s
  | succ fuel ih =>
    simp only [run, GrowthSearchChecker.excludes, hp, hh]
    split
    · rfl
    · split
      · rfl
      · simp only [allCount_fst]
        simp_rw [ih]
        have hm := congrArg
          (fun xs => xs.all (GrowthSearchChecker.excludes refPrune refHalt refChoices fuel))
          (packedBranches_refines s (choices s))
        simpa only [List.all_map, Function.comp_def, hc] using hm

/-- Overlap eligibility computed directly on bounded integer masks. -/
def eligible (stabs : List (BitVec n)) (s : PackedNode n) (q : Fin n) : Bool :=
  decide (s.chosen.getLsbD q.val = false ∧ s.forbidden.getLsbD q.val = false ∧
    ∀ stab ∈ stabs, 2 * count (addBit q s.chosen &&& stab) ≤ count stab)

theorem eligible_refines (stabs : List (BitVec n)) (s : PackedNode n) (q : Fin n) :
    eligible stabs s q =
      GrowthSearchChecker.overlapEligible (stabs.map decode) s.toNode q := by
  simp [eligible, GrowthSearchChecker.overlapEligible, PackedNode.toNode,
    count_eq_card, decode_and, decode_insert]

def firstRow (rows : List (BitVec n)) (s : PackedNode n) : Option (BitVec n) :=
  rows.find? (fun row => oddOverlap row s.chosen)

theorem firstRow_refines (rows : List (BitVec n)) (s : PackedNode n) :
    GrowthSearchChecker.unsatisfiedRow (rows.map vector) s.toNode =
      (firstRow rows s).map vector := by
  simp only [GrowthSearchChecker.unsatisfiedRow, List.find?_map, firstRow,
    oddOverlap_correct, PackedNode.toNode, Function.comp_def]
  rfl

def rowChoices (rows stabs : List (BitVec n)) (s : PackedNode n) : List (Fin n) :=
  match firstRow rows s with
  | none => []
  | some row => (List.finRange n).filter (fun q =>
      decide (s.chosen.getLsbD q.val = false ∧ s.forbidden.getLsbD q.val = false ∧
        row.getLsbD q.val = true) && eligible stabs s q)

theorem rowChoices_refines (rows stabs : List (BitVec n)) (s : PackedNode n) :
    rowChoices rows stabs s = GrowthSearchChecker.growthChoices (rows.map vector)
      (List.finRange n) (GrowthSearchChecker.overlapEligible (stabs.map decode)) s.toNode := by
  unfold rowChoices GrowthSearchChecker.growthChoices
  rw [firstRow_refines]
  cases firstRow rows s with
  | none => rfl
  | some row =>
    simp only [Option.map_some]
    apply List.filter_congr
    intro q _
    have hv : vector row q ≠ 0 ↔ row.getLsbD q.val = true := by
      unfold vector
      cases row.getLsbD q.val <;> decide
    simp only [PackedNode.toNode, eligible_refines, mem_decode, hv, Bool.not_eq_true]

end GrowthSearchMask
#print axioms GrowthSearchMask.decode_xor
#print axioms GrowthSearchMask.decode_insert
#print axioms GrowthSearchMask.count_eq_card

#print axioms GrowthSearchMask.oddOverlap_correct
#print axioms GrowthSearchMask.run_refines

#print axioms GrowthSearchMask.eligible_refines
#print axioms GrowthSearchMask.rowChoices_refines
