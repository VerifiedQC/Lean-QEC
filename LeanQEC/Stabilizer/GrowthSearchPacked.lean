import LeanQEC.Stabilizer.GrowthSearchMask
import LeanQEC.Stabilizer.GrowthSearchCertificate

/-! Packed implementation of the base reference checker (size, overlap and
max-cover). Row-space pruning and cycle roots are separate extensions. -/
namespace GrowthSearchPacked
open GrowthSearchMask
variable {n r : ℕ}

def unsatisfied (rows : Fin r → BitVec n) (s : PackedNode n) : List (Fin r) :=
  (List.finRange r).filter (fun i => oddOverlap (rows i) s.chosen)

def coverage (rows : Fin r → BitVec n) (s : PackedNode n) (q : Fin n) : ℕ :=
  ((unsatisfied rows s).filter (fun i => (rows i).getLsbD q.val)).length

def eligibleList (stabs : List (BitVec n)) (s : PackedNode n) : List (Fin n) :=
  (List.finRange n).filter (eligible stabs s)

def maxCover (rows : Fin r → BitVec n) (stabs : List (BitVec n)) (s : PackedNode n) : ℕ :=
  (eligibleList stabs s).foldr (fun q k => max (coverage rows s q) k) 0

def prune (rows : Fin r → BitVec n) (stabs : List (BitVec n))
    (budget : ℕ) (s : PackedNode n) : Bool :=
  decide (budget < count s.chosen ∨
    (budget - count s.chosen) * maxCover rows stabs s < (unsatisfied rows s).length)

lemma unsatisfied_toFinset (rows : Fin r → BitVec n) (s : PackedNode n) :
    (unsatisfied rows s).toFinset =
      GrowthSearchChecker.unsatisfiedChecks (fun i => vector (rows i)) s.toNode := by
  ext i
  simp [unsatisfied, GrowthSearchChecker.unsatisfiedChecks, PackedNode.toNode,
    oddOverlap_correct]

lemma unsatisfied_nodup (rows : Fin r → BitVec n) (s : PackedNode n) :
    (unsatisfied rows s).Nodup := by
  exact List.Nodup.filter _ (List.nodup_finRange r)

lemma unsatisfied_length (rows : Fin r → BitVec n) (s : PackedNode n) :
    (unsatisfied rows s).length =
      (GrowthSearchChecker.unsatisfiedChecks (fun i => vector (rows i)) s.toNode).card := by
  rw [← unsatisfied_toFinset, List.toFinset_card_of_nodup (unsatisfied_nodup rows s)]

lemma vector_ne_zero (bits : BitVec n) (q : Fin n) :
    vector bits q ≠ 0 ↔ bits.getLsbD q.val = true := by
  unfold vector
  cases bits.getLsbD q.val <;> decide

lemma coverage_correct (rows : Fin r → BitVec n) (s : PackedNode n) (q : Fin n) :
    coverage rows s q =
      (GrowthSearchChecker.unsatisfiedChecks (fun i => vector (rows i)) s.toNode ∩
       GrowthSearchChecker.touchedChecks (fun i => vector (rows i)) q).card := by
  have hn := List.Nodup.filter (fun i => (rows i).getLsbD q.val) (unsatisfied_nodup rows s)
  have he : ((unsatisfied rows s).filter (fun i => (rows i).getLsbD q.val)).toFinset =
      GrowthSearchChecker.unsatisfiedChecks (fun i => vector (rows i)) s.toNode ∩
       GrowthSearchChecker.touchedChecks (fun i => vector (rows i)) q := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_inter]
    rw [← List.mem_toFinset, unsatisfied_toFinset]
    simp [GrowthSearchChecker.touchedChecks, vector_ne_zero]
  rw [coverage, ← List.toFinset_card_of_nodup hn, he]

lemma eligibleList_toFinset (stabs : List (BitVec n)) (s : PackedNode n) :
    (eligibleList stabs s).toFinset = GrowthSearchChecker.eligibleBits (stabs.map decode) s.toNode := by
  ext q
  simp [eligibleList, GrowthSearchChecker.eligibleBits, eligible_refines]

lemma foldr_max_eq_sup {α : Type*} [DecidableEq α] (xs : List α) (f : α → ℕ) :
    xs.foldr (fun q k => max (f q) k) 0 = xs.toFinset.sup f := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

lemma maxCover_correct (rows : Fin r → BitVec n) (stabs : List (BitVec n)) (s : PackedNode n) :
    maxCover rows stabs s =
      GrowthSearchChecker.maximumCover (fun i => vector (rows i)) (stabs.map decode) s.toNode := by
  rw [maxCover, foldr_max_eq_sup, eligibleList_toFinset]
  have hc : coverage rows s = fun q =>
      (GrowthSearchChecker.unsatisfiedChecks (fun i => vector (rows i)) s.toNode ∩
       GrowthSearchChecker.touchedChecks (fun i => vector (rows i)) q).card :=
    funext (coverage_correct rows s)
  rw [hc]
  rfl

lemma prune_refines (rows : Fin r → BitVec n) (stabs : List (BitVec n))
    (budget : ℕ) (s : PackedNode n) :
    prune rows stabs budget s = GrowthSearchChecker.coverPrune
      (fun i => vector (rows i)) (stabs.map decode) budget s.toNode := by
  simp only [prune, GrowthSearchChecker.coverPrune, count_eq_card, PackedNode.toNode,
    maxCover_correct, unsatisfied_length]
  rfl

/-- The returned natural number counts visited entries, not elapsed time. -/
def search (rows : Fin r → BitVec n) (stabs : List (BitVec n))
    (budget fuel : ℕ) (s : PackedNode n) : Bool × ℕ :=
  run (prune rows stabs budget)
    (fun s => (firstRow ((List.finRange r).map rows) s).isNone)
    (rowChoices ((List.finRange r).map rows) stabs) fuel s

theorem search_refines (rows : Fin r → BitVec n) (stabs : List (BitVec n))
    (budget fuel : ℕ) (s : PackedNode n) :
    (search rows stabs budget fuel s).1 = GrowthSearchChecker.prunedExcludes
      (fun i => vector (rows i)) (stabs.map decode) budget fuel s.toNode := by
  unfold search GrowthSearchChecker.prunedExcludes GrowthSearchChecker.growthExcludes
  apply run_refines
  · exact prune_refines rows stabs budget
  · intro s
    have h := congrArg Option.isNone (firstRow_refines ((List.finRange r).map rows) s)
    simpa [List.map_map, Function.comp_def] using h.symm
  · intro s
    simpa [List.map_map, Function.comp_def] using rowChoices_refines ((List.finRange r).map rows) stabs s

lemma support_vector (bits : BitVec n) : GrowthSearchBounds.support (vector bits) = decode bits := by
  ext q
  simp [GrowthSearchBounds.support, vector_ne_zero]

lemma supportVector_decode (bits : BitVec n) :
    GrowthSearchTriviality.supportVector (decode bits) = vector bits := by
  ext q
  simp [GrowthSearchTriviality.supportVector, vector]

lemma vector_xor (a b : BitVec n) : vector (a ^^^ b) = vector a + vector b := by
  ext q
  simp only [vector, BitVec.getLsbD_xor, Pi.add_apply]
  cases a.getLsbD q.val <;> cases b.getLsbD q.val <;> decide

lemma vector_zero_iff (bits : BitVec n) : (∀ q, vector bits q = 0) ↔ bits = 0 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hq := h ⟨i, hi⟩
    change (if bits.getLsbD i then (1 : ZMod 2) else 0) = 0 at hq
    cases hb : bits.getLsbD i <;> simp_all
  · rintro rfl
    simp [vector]

def reduce : List (Fin n × BitVec n) → BitVec n → Bool
  | [], bits => decide (bits = 0)
  | (pivot, row) :: rest, bits =>
    reduce rest (if bits.getLsbD pivot.val then bits ^^^ row else bits)

def reducerVectors (basis : List (Fin n × BitVec n)) :
    List (GrowthSearchTriviality.ReducerRow n) :=
  basis.map (fun b => (b.1, vector b.2))

theorem reduce_refines (basis : List (Fin n × BitVec n)) (bits : BitVec n) :
    reduce basis bits = GrowthSearchTriviality.reducesToZero (reducerVectors basis) (vector bits) := by
  induction basis generalizing bits with
  | nil => simp [reduce, reducerVectors, GrowthSearchTriviality.reducesToZero, vector_zero_iff]
  | cons b rest ih =>
    obtain ⟨pivot, row⟩ := b
    change reduce rest (if bits.getLsbD pivot.val then bits ^^^ row else bits) =
      GrowthSearchTriviality.reducesToZero (reducerVectors rest)
        (if vector bits pivot = 0 then vector bits else vector bits + vector row)
    rw [← vector_xor]
    cases hb : bits.getLsbD pivot.val
    · have hp : vector bits pivot = 0 := by
        change (if bits.getLsbD pivot.val then (1 : ZMod 2) else 0) = 0
        rw [hb]
        decide
      simpa [hb, hp] using ih bits
    · have hp : vector bits pivot ≠ 0 := by
        change (if bits.getLsbD pivot.val then (1 : ZMod 2) else 0) ≠ 0
        rw [hb]
        decide
      simpa [hb, hp] using ih (bits ^^^ row)

def trivial (basis : List (Fin n × BitVec n)) (s : PackedNode n) : Bool :=
  decide (0 < count s.chosen) && reduce basis s.chosen

theorem trivial_refines (basis : List (Fin n × BitVec n)) (s : PackedNode n) :
    trivial basis s = GrowthSearchTriviality.trivialPrune (reducerVectors basis) s.toNode := by
  simp only [trivial, GrowthSearchTriviality.trivialPrune, PackedNode.toNode,
    count_eq_card, Finset.card_pos, reduce_refines, supportVector_decode]
  rfl

/-- Packed minimum-logical search, including row-space pruning, with node counts. -/
def minimalSearch {t : ℕ} (rows : Fin r → BitVec n) (stabs : Fin t → BitVec n)
    (basis : List (Fin n × BitVec n)) (budget fuel : ℕ) (s : PackedNode n) : Bool × ℕ :=
  let generators := (List.finRange t).map stabs
  run (fun s => prune rows generators budget s || trivial basis s)
    (fun s => (firstRow ((List.finRange r).map rows) s).isNone)
    (rowChoices ((List.finRange r).map rows) generators) fuel s

theorem minimalSearch_refines {t : ℕ} (rows : Fin r → BitVec n) (stabs : Fin t → BitVec n)
    (basis : List (Fin n × BitVec n)) (budget fuel : ℕ) (s : PackedNode n) :
    (minimalSearch rows stabs basis budget fuel s).1 =
      GrowthSearchCertificate.minimalExcludes (fun i => vector (rows i))
        (fun i => vector (stabs i)) (reducerVectors basis) budget fuel s.toNode := by
  unfold minimalSearch GrowthSearchCertificate.minimalExcludes GrowthSearchChecker.growthExcludes
  simp only [support_vector]
  apply run_refines
  · intro s
    simp only [prune_refines, trivial_refines, List.map_map, Function.comp_def]
  · intro s
    have h := congrArg Option.isNone (firstRow_refines ((List.finRange r).map rows) s)
    simpa [List.map_map, Function.comp_def] using h.symm
  · intro s
    simpa [List.map_map, Function.comp_def] using
      rowChoices_refines ((List.finRange r).map rows) ((List.finRange t).map stabs) s

end GrowthSearchPacked
#print axioms GrowthSearchPacked.search_refines

#print axioms GrowthSearchPacked.minimalSearch_refines
