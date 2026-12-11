import LeanQEC.Stabilizer.GrowthSearchPacked

/-! Incremental size/overlap state and sparse eligibility. The preservation
proofs make the parent overlap invariant explicit; they are prerequisites for
replacing the whole-mask scan in the packed reference search. -/
namespace GrowthSearchSparse
open GrowthSearchMask
variable {n t : ℕ}

lemma count_addBit (bits : BitVec n) (q : Fin n) (hq : bits.getLsbD q.val = false) :
    count (addBit q bits) = count bits + 1 := by
  rw [count_eq_card, decode_insert, count_eq_card]
  apply Finset.card_insert_of_notMem
  simp only [mem_decode, hq, Bool.false_eq_true, not_false_eq_true]

lemma overlap_addBit (bits stab : BitVec n) (q : Fin n)
    (hq : bits.getLsbD q.val = false) :
    count (addBit q bits &&& stab) = count (bits &&& stab) +
      if stab.getLsbD q.val then 1 else 0 := by
  rw [count_and, decode_insert, count_and]
  have hn : q ∉ decode bits := by simp only [mem_decode, hq, Bool.false_eq_true, not_false_eq_true]
  by_cases hs : q ∈ decode stab
  · have he : insert q (decode bits) ∩ decode stab = insert q (decode bits ∩ decode stab) := by
      ext i
      by_cases hi : i = q
      · subst i
        simp [hs]
      · simp [hi]
    rw [he, Finset.card_insert_of_notMem (fun h => hn (Finset.mem_inter.mp h).1)]
    have hb := (mem_decode stab q).mp hs
    simp only [hb, if_true]
  · have he : insert q (decode bits) ∩ decode stab = decode bits ∩ decode stab := by
      ext i
      by_cases hi : i = q
      · subst i
        simp [hs]
      · simp [hi]
    rw [he]
    have hb : stab.getLsbD q.val = false := Bool.eq_false_iff.mpr (by simpa only [mem_decode] using hs)
    simp only [hb, Bool.false_eq_true, if_false, Nat.add_zero]

structure State (n t : ℕ) where
  chosen : BitVec n
  forbidden : BitVec n
  size : ℕ
  overlaps : Fin t → ℕ

def State.toPacked (s : State n t) : PackedNode n := ⟨s.chosen, s.forbidden⟩

/-- Stored counts agree with the chosen support, which already satisfies every
stabilizer overlap bound. No validity claim is made about arbitrary states. -/
def Valid (stabs : Fin t → BitVec n) (s : State n t) : Prop :=
  s.size = count s.chosen ∧
  (∀ i, s.overlaps i = count (s.chosen &&& stabs i)) ∧
  (∀ i, 2 * s.overlaps i ≤ count (stabs i))

def eligible (weights : Fin t → ℕ) (incident : Fin n → List (Fin t))
    (s : State n t) (q : Fin n) : Bool :=
  decide (s.chosen.getLsbD q.val = false ∧ s.forbidden.getLsbD q.val = false) &&
    (incident q).all (fun i => decide (2 * (s.overlaps i + 1) ≤ weights i))

/-- Sparse incident lists must contain exactly the stabilizers touching the bit.
Duplicate indices merely repeat a test; they do not affect soundness/equivalence. -/
theorem eligible_refines (stabs : Fin t → BitVec n) (weights : Fin t → ℕ)
    (incident : Fin n → List (Fin t))
    (hw : ∀ i, weights i = count (stabs i))
    (hi : ∀ q i, i ∈ incident q ↔ (stabs i).getLsbD q.val = true)
    (s : State n t) (hs : Valid stabs s) (q : Fin n) :
    eligible weights incident s q = GrowthSearchMask.eligible
      ((List.finRange t).map stabs) s.toPacked q := by
  apply Bool.eq_iff_iff.mpr
  simp only [eligible, GrowthSearchMask.eligible, State.toPacked,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall_mem_map]
  constructor
  · rintro ⟨⟨hq, hf⟩, hlocal⟩
    refine ⟨hq, hf, ?_⟩
    intro i _
    rw [overlap_addBit s.chosen (stabs i) q hq]
    by_cases hb : (stabs i).getLsbD q.val = true
    · simpa only [hb, if_true, ← hs.2.1 i, ← hw i] using hlocal i ((hi q i).mpr hb)
    · have hz : (stabs i).getLsbD q.val = false := Bool.eq_false_iff.mpr hb
      simpa only [hz, Bool.false_eq_true, if_false, Nat.add_zero, ← hs.2.1 i] using hs.2.2 i
  · rintro ⟨hq, hf, hfull⟩
    refine ⟨⟨hq, hf⟩, ?_⟩
    intro i himem
    have hb := (hi q i).mp himem
    have h := hfull i (by simp)
    rw [overlap_addBit s.chosen (stabs i) q hq] at h
    simpa only [hb, if_true, ← hs.2.1 i, ← hw i] using h

/-- Counts are updated without scanning a mask; evaluating one overlap counter
uses the corresponding stabilizer's single incidence bit. -/
def add (stabs : Fin t → BitVec n) (q : Fin n) (s : State n t) : State n t :=
  ⟨addBit q s.chosen, s.forbidden, s.size + 1,
   fun i => s.overlaps i + if (stabs i).getLsbD q.val then 1 else 0⟩

def ban (q : Fin n) (s : State n t) : State n t :=
  { s with forbidden := addBit q s.forbidden }

theorem ban_valid (stabs : Fin t → BitVec n) (q : Fin n) (s : State n t)
    (hs : Valid stabs s) : Valid stabs (ban q s) := hs

theorem add_valid (stabs : Fin t → BitVec n) (q : Fin n) (s : State n t)
    (hs : Valid stabs s)
    (he : GrowthSearchMask.eligible ((List.finRange t).map stabs) s.toPacked q = true) :
    Valid stabs (add stabs q s) := by
  have h := of_decide_eq_true he
  have hq : s.chosen.getLsbD q.val = false := h.1
  refine ⟨?_, ?_, ?_⟩
  · change s.size + 1 = count (addBit q s.chosen)
    rw [count_addBit s.chosen q hq, hs.1]
  · intro i
    change s.overlaps i + _ = count (addBit q s.chosen &&& stabs i)
    rw [overlap_addBit s.chosen (stabs i) q hq, hs.2.1 i]
  · intro i
    have hb := h.2.2 (stabs i) (List.mem_map.mpr ⟨i, by simp, rfl⟩)
    change 2 * (s.overlaps i + _) ≤ count (stabs i)
    change 2 * count (addBit q s.chosen &&& stabs i) ≤ count (stabs i) at hb
    rw [overlap_addBit s.chosen (stabs i) q hq, ← hs.2.1 i] at hb
    exact hb

/-- The sparse runtime test alone suffices to preserve the invariant once its
static incidence/weight certificates and the parent invariant are established. -/
theorem add_valid_of_sparse (stabs : Fin t → BitVec n) (weights : Fin t → ℕ)
    (incident : Fin n → List (Fin t))
    (hw : ∀ i, weights i = count (stabs i))
    (hi : ∀ q i, i ∈ incident q ↔ (stabs i).getLsbD q.val = true)
    (s : State n t) (hs : Valid stabs s) (q : Fin n)
    (he : eligible weights incident s q = true) : Valid stabs (add stabs q s) := by
  apply add_valid stabs q s hs
  rwa [← eligible_refines stabs weights incident hw hi s hs q]

lemma parity_increment (k : ℕ) (b : Bool) :
    decide ((k + if b then 1 else 0) % 2 ≠ 0) =
      Bool.xor (decide (k % 2 ≠ 0)) b := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
    cases b <;> simp [Nat.add_mod, hk]

lemma oddOverlap_addBit (row bits : BitVec n) (q : Fin n)
    (hq : bits.getLsbD q.val = false) :
    oddOverlap row (addBit q bits) = Bool.xor (oddOverlap row bits) (row.getLsbD q.val) := by
  unfold oddOverlap
  rw [BitVec.and_comm row (addBit q bits), BitVec.and_comm row bits,
    overlap_addBit bits row q hq]
  exact parity_increment _ _

/-- Runtime syndrome cache, separated from the overlap state to keep both
invariants and their static data dependencies explicit. -/
structure RuntimeState (n r t : ℕ) where
  overlap : State n t
  syndrome : BitVec r

def RuntimeValid {r : ℕ} (rows : Fin r → BitVec n) (stabs : Fin t → BitVec n)
    (s : RuntimeState n r t) : Prop :=
  Valid stabs s.overlap ∧ ∀ i,
    s.syndrome.getLsbD i.val = oddOverlap (rows i) s.overlap.chosen

def addRuntime {r : ℕ} (stabs : Fin t → BitVec n) (columns : Fin n → BitVec r)
    (q : Fin n) (s : RuntimeState n r t) : RuntimeState n r t :=
  ⟨add stabs q s.overlap, s.syndrome ^^^ columns q⟩

def banRuntime {r : ℕ} (q : Fin n) (s : RuntimeState n r t) : RuntimeState n r t :=
  { s with overlap := ban q s.overlap }

theorem banRuntime_valid {r : ℕ} (rows : Fin r → BitVec n) (stabs : Fin t → BitVec n)
    (q : Fin n) (s : RuntimeState n r t) (hs : RuntimeValid rows stabs s) :
    RuntimeValid rows stabs (banRuntime q s) := hs

/-- The cached syndrome changes by one column XOR. -/
theorem addRuntime_valid {r : ℕ} (rows : Fin r → BitVec n) (stabs : Fin t → BitVec n)
    (columns : Fin n → BitVec r)
    (hcolumns : ∀ q i, (columns q).getLsbD i.val = (rows i).getLsbD q.val)
    (weights : Fin t → ℕ) (incident : Fin n → List (Fin t))
    (hw : ∀ i, weights i = count (stabs i))
    (hi : ∀ q i, i ∈ incident q ↔ (stabs i).getLsbD q.val = true)
    (s : RuntimeState n r t) (hs : RuntimeValid rows stabs s) (q : Fin n)
    (he : eligible weights incident s.overlap q = true) :
    RuntimeValid rows stabs (addRuntime stabs columns q s) := by
  refine ⟨add_valid_of_sparse stabs weights incident hw hi s.overlap hs.1 q he, ?_⟩
  intro i
  have hq : s.overlap.chosen.getLsbD q.val = false := by
    have hh : (s.overlap.chosen.getLsbD q.val = false ∧
      s.overlap.forbidden.getLsbD q.val = false) ∧
      (incident q).all (fun i => decide (2 * (s.overlap.overlaps i + 1) ≤ weights i)) = true := by
      simpa only [eligible, Bool.and_eq_true, decide_eq_true_eq] using he
    exact hh.1.1
  change (s.syndrome ^^^ columns q).getLsbD i.val =
    oddOverlap (rows i) (addBit q s.overlap.chosen)
  rw [BitVec.getLsbD_xor, hs.2 i, hcolumns q i, oddOverlap_addBit (rows i) _ q hq]

def unsatisfiedCached {r : ℕ} (s : RuntimeState n r t) : List (Fin r) :=
  (List.finRange r).filter (fun i => s.syndrome.getLsbD i.val)

lemma unsatisfiedCached_refines {r : ℕ} (rows : Fin r → BitVec n)
    (stabs : Fin t → BitVec n) (s : RuntimeState n r t) (hs : RuntimeValid rows stabs s) :
    unsatisfiedCached s = GrowthSearchPacked.unsatisfied rows s.overlap.toPacked := by
  unfold unsatisfiedCached GrowthSearchPacked.unsatisfied
  apply List.filter_congr
  intro i _
  exact hs.2 i

def coverageCached {r : ℕ} (checkIncident : Fin n → List (Fin r))
    (s : RuntimeState n r t) (q : Fin n) : ℕ :=
  ((checkIncident q).filter (fun i => s.syndrome.getLsbD i.val)).length

/-- Coverage counts inspect a column's sparse support, not all check rows. -/
lemma coverageCached_refines {r : ℕ} (rows : Fin r → BitVec n)
    (stabs : Fin t → BitVec n) (checkIncident : Fin n → List (Fin r))
    (hcols : ∀ q, checkIncident q = (List.finRange r).filter (fun i => (rows i).getLsbD q.val))
    (s : RuntimeState n r t) (hs : RuntimeValid rows stabs s) (q : Fin n) :
    coverageCached checkIncident s q = GrowthSearchPacked.coverage rows s.overlap.toPacked q := by
  unfold coverageCached GrowthSearchPacked.coverage
  rw [hcols q, ← unsatisfiedCached_refines rows stabs s hs]
  simp only [unsatisfiedCached, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro i _
  exact Bool.and_comm _ _

def candidatesCached {r : ℕ} (rowBits : Fin r → List (Fin n)) (s : RuntimeState n r t) : List (Fin n) :=
  (unsatisfiedCached s).flatMap rowBits

lemma noncandidate_coverage_zero {r : ℕ} (rows : Fin r → BitVec n)
    (stabs : Fin t → BitVec n) (rowBits : Fin r → List (Fin n))
    (hrows : ∀ i q, q ∈ rowBits i ↔ (rows i).getLsbD q.val = true)
    (s : RuntimeState n r t) (hs : RuntimeValid rows stabs s) (q : Fin n)
    (hq : q ∉ candidatesCached rowBits s) :
    GrowthSearchPacked.coverage rows s.overlap.toPacked q = 0 := by
  unfold GrowthSearchPacked.coverage
  rw [← unsatisfiedCached_refines rows stabs s hs]
  have hz : (unsatisfiedCached s).filter (fun i => (rows i).getLsbD q.val) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi hbit
    exact hq (List.mem_flatMap.mpr ⟨i, hi, (hrows i q).mpr hbit⟩)
  rw [hz]
  rfl

/-- Removing zero-valued candidates does not alter a maximum; duplicate
candidates also do not alter it. -/
lemma sparse_max_eq {α : Type*} [DecidableEq α] (all sparse : List α)
    (f : α → ℕ) (allow : α → Bool)
    (hsub : ∀ q ∈ sparse, q ∈ all)
    (hzero : ∀ q ∈ all, q ∉ sparse → f q = 0) :
    (sparse.filter allow).foldr (fun q k => max (f q) k) 0 =
      (all.filter allow).foldr (fun q k => max (f q) k) 0 := by
  rw [GrowthSearchPacked.foldr_max_eq_sup, GrowthSearchPacked.foldr_max_eq_sup]
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro q hq
    obtain ⟨hqs, ha⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
    exact Finset.le_sup (f := f) (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hsub q hqs, ha⟩))
  · apply Finset.sup_le
    intro q hq
    obtain ⟨hqa, ha⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
    by_cases hqs : q ∈ sparse
    · exact Finset.le_sup (f := f) (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hqs, ha⟩))
    · rw [hzero q hqa hqs]
      exact Nat.zero_le _

def maxCoverCached {r : ℕ} (rowBits : Fin r → List (Fin n))
    (checkIncident : Fin n → List (Fin r)) (weights : Fin t → ℕ)
    (stabIncident : Fin n → List (Fin t)) (s : RuntimeState n r t) : ℕ :=
  ((candidatesCached rowBits s).filter (eligible weights stabIncident s.overlap)).foldr
    (fun q k => max (coverageCached checkIncident s q) k) 0

theorem maxCoverCached_refines {r : ℕ} (rows : Fin r → BitVec n) (stabs : Fin t → BitVec n)
    (rowBits : Fin r → List (Fin n)) (checkIncident : Fin n → List (Fin r))
    (weights : Fin t → ℕ) (stabIncident : Fin n → List (Fin t))
    (hrows : ∀ i q, q ∈ rowBits i ↔ (rows i).getLsbD q.val = true)
    (hcols : ∀ q, checkIncident q = (List.finRange r).filter (fun i => (rows i).getLsbD q.val))
    (hw : ∀ i, weights i = count (stabs i))
    (hi : ∀ q i, i ∈ stabIncident q ↔ (stabs i).getLsbD q.val = true)
    (s : RuntimeState n r t) (hs : RuntimeValid rows stabs s) :
    maxCoverCached rowBits checkIncident weights stabIncident s = GrowthSearchPacked.maxCover
      rows ((List.finRange t).map stabs) s.overlap.toPacked := by
  have he : eligible weights stabIncident s.overlap =
      GrowthSearchMask.eligible ((List.finRange t).map stabs) s.overlap.toPacked :=
    funext (eligible_refines stabs weights stabIncident hw hi s.overlap hs.1)
  have hc : coverageCached checkIncident s = GrowthSearchPacked.coverage rows s.overlap.toPacked :=
    funext (coverageCached_refines rows stabs checkIncident hcols s hs)
  unfold maxCoverCached GrowthSearchPacked.maxCover GrowthSearchPacked.eligibleList
  rw [he, hc]
  exact sparse_max_eq (List.finRange n) (candidatesCached rowBits s) _ _
    (by intros; simp) (fun q _ hq => noncandidate_coverage_zero rows stabs rowBits hrows s hs q hq)

end GrowthSearchSparse
#print axioms GrowthSearchSparse.eligible_refines
#print axioms GrowthSearchSparse.add_valid

#print axioms GrowthSearchSparse.add_valid_of_sparse

#print axioms GrowthSearchSparse.addRuntime_valid

#print axioms GrowthSearchSparse.maxCoverCached_refines
