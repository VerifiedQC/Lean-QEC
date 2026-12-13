import LeanQEC.Stabilizer.DistanceCertificate

/-! A conservative executable growth-search skeleton. `true` means exclusion;
`false` includes witnesses and exhausted recursion budgets. The soundness theorem
requires explicit coverage and pruning proofs. No concrete BB784 bound is asserted.
-/
namespace GrowthSearchChecker

variable {α : Type*} [DecidableEq α]

structure Node (α : Type*) where
  chosen : Finset α
  forbidden : Finset α
  deriving DecidableEq

/-- The target support is still possible at this search node. -/
def Compatible (s : Node α) (target : Finset α) : Prop :=
  s.chosen ⊆ target ∧ Disjoint s.forbidden target

/-- Every later sibling forbids all preceding candidates. -/
def branches (s : Node α) : List α → List (Node α)
  | [] => []
  | q :: qs =>
    ⟨insert q s.chosen, s.forbidden⟩ ::
      branches ⟨s.chosen, insert q s.forbidden⟩ qs

/-- Choosing the first candidate in a target preserves that target in one child.
No ordering or duplicate-freedom assumption is needed for coverage. -/
theorem branches_cover (s : Node α) (qs : List α) (target : Finset α)
    (hs : Compatible s target) (hq : ∃ q ∈ qs, q ∈ target) :
    ∃ child ∈ branches s qs, Compatible child target := by
  induction qs generalizing s with
  | nil => simp at hq
  | cons q qs ih =>
    by_cases hmem : q ∈ target
    · refine ⟨⟨insert q s.chosen, s.forbidden⟩, by simp [branches], ?_⟩
      exact ⟨Finset.insert_subset hmem hs.1, hs.2⟩
    · have htail : ∃ v ∈ qs, v ∈ target := by
        obtain ⟨v, hv, ht⟩ := hq
        simp only [List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact (hmem ht).elim
        · exact ⟨v, hv, ht⟩
      have hnext : Compatible ⟨s.chosen, insert q s.forbidden⟩ target := by
        exact ⟨hs.1, Finset.disjoint_insert_left.mpr ⟨hmem, hs.2⟩⟩
      obtain ⟨child, hc, ht⟩ := ih _ hnext htail
      exact ⟨child, by simp only [branches, List.mem_cons]; exact Or.inr hc, ht⟩

/-- Sound pruning may close a node. Otherwise a halt or a depleted budget is
inconclusive. All children must certify exclusion before the parent does. -/
def excludes (prune halt : Node α → Bool) (choices : Node α → List α) :
    ℕ → Node α → Bool
  | 0, s => prune s
  | fuel + 1, s =>
    if prune s then true
    else if halt s then false
    else (branches s (choices s)).all (excludes prune halt choices fuel)

/-- An excluded node has no admissible target. In particular a recursion-budget
stop cannot be used as evidence of exclusion. -/
theorem excludes_sound (Good : Finset α → Prop)
    (prune halt : Node α → Bool) (choices : Node α → List α)
    (prune_sound : ∀ s target, Good target → Compatible s target → prune s = false)
    (choice_cover : ∀ s target, Good target → Compatible s target →
      prune s = false → halt s = false → ∃ q ∈ choices s, q ∈ target)
    (fuel : ℕ) (s : Node α) (h : excludes prune halt choices fuel s = true) :
    ∀ target, Good target → ¬ Compatible s target := by
  induction fuel generalizing s with
  | zero =>
    intro target hg hs
    have hp := prune_sound s target hg hs
    simp [excludes, hp] at h
  | succ fuel ih =>
    intro target hg hs
    have hp := prune_sound s target hg hs
    by_cases hh : halt s = true
    · simp [excludes, hp, hh] at h
    · have hh' : halt s = false := Bool.eq_false_iff.mpr hh
      obtain ⟨child, hc, ht⟩ := branches_cover s (choices s) target hs
        (choice_cover s target hg hs hp hh')
      have hall : (branches s (choices s)).all (excludes prune halt choices fuel) = true := by
        simpa [excludes, hp, hh'] using h
      exact ih child (List.all_eq_true.mp hall child hc) target hg ht

/-- A zero-syndrome completion must extend an unsatisfied row at a new bit. -/
theorem unsatisfied_row_extension (row : α → ZMod 2)
    (chosen target : Finset α) (hsub : chosen ⊆ target)
    (hchosen : ∑ q ∈ chosen, row q ≠ 0)
    (htarget : ∑ q ∈ target, row q = 0) :
    ∃ q ∈ target, q ∉ chosen ∧ row q ≠ 0 := by
  by_contra h
  have hz : ∀ q ∈ target, q ∉ chosen → row q = 0 := by
    intro q hq hn
    by_contra hne
    exact h ⟨q, hq, hn, hne⟩
  exact hchosen ((Finset.sum_subset hsub hz).trans htarget)

/-- Stabilizer overlap eligibility cannot reject a bit of an admissible target. -/
theorem overlap_extension (chosen target stab : Finset α) (q : α)
    (hsub : chosen ⊆ target) (hq : q ∈ target)
    (hbound : 2 * (target ∩ stab).card ≤ stab.card) :
    2 * (insert q chosen ∩ stab).card ≤ stab.card := by
  have hinc : insert q chosen ∩ stab ⊆ target ∩ stab :=
    Finset.inter_subset_inter_right (Finset.insert_subset hq hsub)
  exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hinc)).trans hbound

omit [DecidableEq α] in
/-- If every unsatisfied row is touched by some remaining bit, and each such bit
covers at most `maxCover` rows, there must be enough remaining bits. The bound is
computed at the current node: no assumption about later branch heuristics occurs. -/
theorem cover_count {β : Type*} [DecidableEq β]
    (unsatisfied : Finset β) (remaining : Finset α) (touches : α → Finset β)
    (maxCover : ℕ)
    (covered : ∀ r ∈ unsatisfied, ∃ q ∈ remaining, r ∈ touches q)
    (per_bit : ∀ q ∈ remaining, (unsatisfied ∩ touches q).card ≤ maxCover) :
    unsatisfied.card ≤ remaining.card * maxCover := by
  have hsub : unsatisfied ⊆ remaining.biUnion (fun q => unsatisfied ∩ touches q) := by
    intro r hr
    obtain ⟨q, hq, ht⟩ := covered r hr
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_inter.mpr ⟨hr, ht⟩⟩
  calc
    unsatisfied.card ≤ (remaining.biUnion (fun q => unsatisfied ∩ touches q)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ q ∈ remaining, (unsatisfied ∩ touches q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ remaining, maxCover := Finset.sum_le_sum per_bit
    _ = remaining.card * maxCover := by simp

/-- The current eligible set may overapproximate the target's remaining bits.
This is the precise hypothesis needed to use a max-cover pruning calculation. -/
theorem maxcover_bound {β : Type*} [DecidableEq β]
    (chosen target eligible : Finset α) (unsatisfied : Finset β)
    (touches : α → Finset β) (budget maxCover : ℕ)
    (hsub : chosen ⊆ target) (hbudget : target.card ≤ budget)
    (heligible : target \ chosen ⊆ eligible)
    (covered : ∀ r ∈ unsatisfied, ∃ q ∈ target \ chosen, r ∈ touches q)
    (per_bit : ∀ q ∈ eligible, (unsatisfied ∩ touches q).card ≤ maxCover) :
    unsatisfied.card ≤ (budget - chosen.card) * maxCover := by
  have hc := cover_count unsatisfied (target \ chosen) touches maxCover covered
    (fun q hq => per_bit q (heligible hq))
  have hremaining : (target \ chosen).card ≤ budget - chosen.card := by
    rw [Finset.card_sdiff_of_subset hsub]
    exact Nat.sub_le_sub_right hbudget _
  exact hc.trans (Nat.mul_le_mul_right maxCover hremaining)

/-- The first currently unsatisfied row; choosing the sparsest is an optional
optimization, not a prerequisite for soundness. -/
def unsatisfiedRow (checks : List (α → ZMod 2)) (s : Node α) : Option (α → ZMod 2) :=
  checks.find? (fun row => decide (∑ q ∈ s.chosen, row q ≠ 0))

def growthChoices (checks : List (α → ZMod 2)) (vertices : List α)
    (eligible : Node α → α → Bool) (s : Node α) : List α :=
  match unsatisfiedRow checks s with
  | none => []
  | some row => vertices.filter (fun q => decide
      (q ∉ s.chosen ∧ q ∉ s.forbidden ∧ row q ≠ 0) && eligible s q)

/-- The actual filtered row choices satisfy the abstract coverage interface,
provided eligibility retains all bits of each admissible completion. -/
theorem growthChoices_cover (checks : List (α → ZMod 2)) (vertices : List α)
    (eligible : Node α → α → Bool) (s : Node α) (target : Finset α)
    (hs : Compatible s target)
    (hzero : ∀ row ∈ checks, ∑ q ∈ target, row q = 0)
    (huniv : ∀ q ∈ target, q ∈ vertices)
    (heligible : ∀ q ∈ target, q ∉ s.chosen → eligible s q = true)
    (hhalt : (unsatisfiedRow checks s).isNone = false) :
    ∃ q ∈ growthChoices checks vertices eligible s, q ∈ target := by
  cases hr : unsatisfiedRow checks s with
  | none => simp [hr] at hhalt
  | some row =>
    have hrow : row ∈ checks := List.mem_of_find?_eq_some hr
    have hne : ∑ q ∈ s.chosen, row q ≠ 0 := by
      have hd := List.find?_some hr
      simpa using hd
    obtain ⟨q, hqt, hqc, hqr⟩ := unsatisfied_row_extension row s.chosen target
      hs.1 hne (hzero row hrow)
    have hqf : q ∉ s.forbidden := by
      intro h
      exact Finset.disjoint_left.mp hs.2 h hqt
    refine ⟨q, ?_, hqt⟩
    simp [growthChoices, hr, huniv q hqt, hqc, hqf, hqr, heligible q hqt hqc]

/-- Executable syndrome-guided search with a proof interface for pruning and
eligibility. A halted zero-syndrome node stays inconclusive unless sound pruning
has independently excluded it. -/
def growthExcludes (checks : List (α → ZMod 2)) (vertices : List α)
    (prune : Node α → Bool) (eligible : Node α → α → Bool)
    (fuel : ℕ) (s : Node α) : Bool :=
  excludes prune (fun s => (unsatisfiedRow checks s).isNone)
    (growthChoices checks vertices eligible) fuel s

theorem growthExcludes_sound (checks : List (α → ZMod 2)) (vertices : List α)
    (Good : Finset α → Prop)
    (prune : Node α → Bool) (eligible : Node α → α → Bool)
    (hzero : ∀ target, Good target → ∀ row ∈ checks, ∑ q ∈ target, row q = 0)
    (huniv : ∀ target, Good target → ∀ q ∈ target, q ∈ vertices)
    (hprune : ∀ s target, Good target → Compatible s target → prune s = false)
    (heligible : ∀ s target, Good target → Compatible s target →
      ∀ q ∈ target, q ∉ s.chosen → eligible s q = true)
    (fuel : ℕ) (s : Node α) (h : growthExcludes checks vertices prune eligible fuel s = true) :
    ∀ target, Good target → ¬ Compatible s target := by
  apply excludes_sound Good prune (fun s => (unsatisfiedRow checks s).isNone)
    (growthChoices checks vertices eligible) hprune ?_ fuel s h
  intro s target hg hs _ hh
  exact growthChoices_cover checks vertices eligible s target hs
    (hzero target hg) (huniv target hg) (heligible s target hg hs) hh

/-- The simple size-only specialization is already an executable verified search
for nonempty closed supports. Stronger admissibility/pruning rules use the general
interface above. Singleton roots provide a complete (but expensive) root family. -/
def boundedExcludes (checks : List (α → ZMod 2)) (vertices : List α)
    (budget fuel : ℕ) (s : Node α) : Bool :=
  growthExcludes checks vertices (fun s => decide (budget < s.chosen.card))
    (fun _ _ => true) fuel s

theorem boundedExcludes_sound (checks : List (α → ZMod 2)) (vertices : List α)
    (budget fuel : ℕ) (s : Node α)
    (h : boundedExcludes checks vertices budget fuel s = true)
    (target : Finset α) (hsize : target.card ≤ budget)
    (hzero : ∀ row ∈ checks, ∑ q ∈ target, row q = 0)
    (hvertices : ∀ q ∈ target, q ∈ vertices) : ¬ Compatible s target := by
  apply growthExcludes_sound checks vertices
    (fun t => t.card ≤ budget ∧ (∀ row ∈ checks, ∑ q ∈ t, row q = 0) ∧
      (∀ q ∈ t, q ∈ vertices))
    (fun s => decide (budget < s.chosen.card)) (fun _ _ => true)
    (fun _ ht => ht.2.1) (fun _ ht => ht.2.2) ?_ (by intros; rfl)
    fuel s h target ⟨hsize, hzero, hvertices⟩
  intro s t ht hs
  have hc : s.chosen.card ≤ budget := (Finset.card_le_card hs.1).trans ht.1
  simp [Nat.not_lt.mpr hc]

/-- Complete singleton-root coverage, used for calibration before replacing it
with the much smaller family of cycle-orbit roots. -/
theorem singleton_roots_sound (checks : List (α → ZMod 2)) (vertices : List α)
    (budget fuel : ℕ)
    (h : vertices.all (fun q => boundedExcludes checks vertices budget fuel
      ⟨{q}, ∅⟩) = true)
    (target : Finset α) (hne : target.Nonempty)
    (hzero : ∀ row ∈ checks, ∑ q ∈ target, row q = 0)
    (hvertices : ∀ q ∈ target, q ∈ vertices) : budget < target.card := by
  by_contra hn
  obtain ⟨q, hq⟩ := hne
  have hex := List.all_eq_true.mp h q (hvertices q hq)
  apply boundedExcludes_sound checks vertices budget fuel ⟨{q}, ∅⟩ hex target
    (Nat.le_of_not_gt hn) hzero hvertices
  exact ⟨Finset.singleton_subset_iff.mpr hq, by simp⟩

/-- Eligibility used by the executable overlap-pruned search. -/
def overlapEligible (stabs : List (Finset α)) (s : Node α) (q : α) : Bool :=
  decide (q ∉ s.chosen ∧ q ∉ s.forbidden ∧
    ∀ stab ∈ stabs, 2 * (insert q s.chosen ∩ stab).card ≤ stab.card)

theorem overlapEligible_preserves (stabs : List (Finset α))
    (s : Node α) (target : Finset α) (hs : Compatible s target)
    (ht : ∀ stab ∈ stabs, 2 * (target ∩ stab).card ≤ stab.card)
    (q : α) (hq : q ∈ target) (hn : q ∉ s.chosen) :
    overlapEligible stabs s q = true := by
  apply decide_eq_true
  refine ⟨hn, ?_, ?_⟩
  · intro hf
    exact Finset.disjoint_left.mp hs.2 hf hq
  · intro stab hstab
    exact overlap_extension s.chosen target stab q hs.1 hq (ht stab hstab)

/-- Growing chosen/forbidden sets can only remove eligible bits. -/
theorem overlapEligible_antitone (stabs : List (Finset α)) (s t : Node α)
    (hc : s.chosen ⊆ t.chosen) (hf : s.forbidden ⊆ t.forbidden)
    (q : α) (hq : overlapEligible stabs t q = true) :
    overlapEligible stabs s q = true := by
  have h := of_decide_eq_true hq
  apply decide_eq_true
  refine ⟨fun hq => h.1 (hc hq), fun hq => h.2.1 (hf hq), ?_⟩
  intro stab hstab
  have hi : insert q s.chosen ∩ stab ⊆ insert q t.chosen ∩ stab :=
    Finset.inter_subset_inter_right (Finset.insert_subset_insert q hc)
  exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hi)).trans (h.2.2 stab hstab)

section ConcretePruning
variable {n r : ℕ}

def unsatisfiedChecks (H : Fin r → Fin n → ZMod 2) (s : Node (Fin n)) : Finset (Fin r) :=
  Finset.univ.filter (fun i => ∑ q ∈ s.chosen, H i q ≠ 0)

def touchedChecks (H : Fin r → Fin n → ZMod 2) (q : Fin n) : Finset (Fin r) :=
  Finset.univ.filter (fun i => H i q ≠ 0)

def eligibleBits (stabs : List (Finset (Fin n))) (s : Node (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun q => overlapEligible stabs s q = true)

def maximumCover (H : Fin r → Fin n → ZMod 2)
    (stabs : List (Finset (Fin n))) (s : Node (Fin n)) : ℕ :=
  (eligibleBits stabs s).sup (fun q => (unsatisfiedChecks H s ∩ touchedChecks H q).card)

/-- Size and max-cover pruning, both computed from the current node. -/
def coverPrune (H : Fin r → Fin n → ZMod 2) (stabs : List (Finset (Fin n)))
    (budget : ℕ) (s : Node (Fin n)) : Bool :=
  decide (budget < s.chosen.card ∨
    (budget - s.chosen.card) * maximumCover H stabs s < (unsatisfiedChecks H s).card)

theorem coverPrune_sound (H : Fin r → Fin n → ZMod 2)
    (stabs : List (Finset (Fin n))) (budget : ℕ)
    (s : Node (Fin n)) (target : Finset (Fin n))
    (hs : Compatible s target) (hsize : target.card ≤ budget)
    (hzero : ∀ i, ∑ q ∈ target, H i q = 0)
    (hoverlap : ∀ stab ∈ stabs, 2 * (target ∩ stab).card ≤ stab.card) :
    coverPrune H stabs budget s = false := by
  have hc : s.chosen.card ≤ budget := (Finset.card_le_card hs.1).trans hsize
  have hel : target \ s.chosen ⊆ eligibleBits stabs s := by
    intro q hq
    obtain ⟨hqt, hqn⟩ := Finset.mem_sdiff.mp hq
    simp only [eligibleBits, Finset.mem_filter, Finset.mem_univ, true_and]
    exact overlapEligible_preserves stabs s target hs hoverlap q hqt hqn
  have hcovered : ∀ i ∈ unsatisfiedChecks H s,
      ∃ q ∈ target \ s.chosen, i ∈ touchedChecks H q := by
    intro i hi
    have hne : ∑ q ∈ s.chosen, H i q ≠ 0 := (Finset.mem_filter.mp hi).2
    obtain ⟨q, hqt, hqn, hqi⟩ := unsatisfied_row_extension (H i) s.chosen target
      hs.1 hne (hzero i)
    exact ⟨q, Finset.mem_sdiff.mpr ⟨hqt, hqn⟩, by simp [touchedChecks, hqi]⟩
  have hper : ∀ q ∈ eligibleBits stabs s,
      (unsatisfiedChecks H s ∩ touchedChecks H q).card ≤ maximumCover H stabs s := by
    intro q hq
    unfold maximumCover
    exact Finset.le_sup (f := fun q => (unsatisfiedChecks H s ∩ touchedChecks H q).card) hq
  have hmax := maxcover_bound s.chosen target (eligibleBits stabs s)
    (unsatisfiedChecks H s) (touchedChecks H) budget (maximumCover H stabs s)
    hs.1 hsize hel hcovered hper
  simp [coverPrune, Nat.not_lt.mpr hc, Nat.not_lt.mpr hmax]

/-- A reference implementation with proved size, overlap and max-cover rules.
It deliberately leaves zero-syndrome nodes unresolved; pruning stabilizers and
cycle/symmetry restrictions require their own additional proofs. -/
def prunedExcludes (H : Fin r → Fin n → ZMod 2)
    (stabs : List (Finset (Fin n))) (budget fuel : ℕ) (s : Node (Fin n)) : Bool :=
  growthExcludes ((List.finRange r).map H) (List.finRange n)
    (coverPrune H stabs budget) (overlapEligible stabs) fuel s

theorem prunedExcludes_sound (H : Fin r → Fin n → ZMod 2)
    (stabs : List (Finset (Fin n))) (budget fuel : ℕ) (s : Node (Fin n))
    (h : prunedExcludes H stabs budget fuel s = true)
    (target : Finset (Fin n)) (hsize : target.card ≤ budget)
    (hzero : ∀ i, ∑ q ∈ target, H i q = 0)
    (hoverlap : ∀ stab ∈ stabs, 2 * (target ∩ stab).card ≤ stab.card) :
    ¬ Compatible s target := by
  apply growthExcludes_sound ((List.finRange r).map H) (List.finRange n)
    (fun t => t.card ≤ budget ∧ (∀ i, ∑ q ∈ t, H i q = 0) ∧
      (∀ stab ∈ stabs, 2 * (t ∩ stab).card ≤ stab.card))
    (coverPrune H stabs budget) (overlapEligible stabs) ?_ ?_ ?_ ?_ fuel s h
    target ⟨hsize, hzero, hoverlap⟩
  · intro t ht row hrow
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
    exact ht.2.1 i
  · intros; simp
  · intro s t ht hs
    exact coverPrune_sound H stabs budget s t hs ht.1 ht.2.1 ht.2.2
  · intro s t ht hs q hq hn
    exact overlapEligible_preserves stabs s t hs ht.2.2 q hq hn
end ConcretePruning

end GrowthSearchChecker

#print axioms GrowthSearchChecker.branches_cover
#print axioms GrowthSearchChecker.excludes_sound

#print axioms GrowthSearchChecker.unsatisfied_row_extension
#print axioms GrowthSearchChecker.overlap_extension
#print axioms GrowthSearchChecker.maxcover_bound

#print axioms GrowthSearchChecker.growthExcludes_sound

#print axioms GrowthSearchChecker.singleton_roots_sound

#print axioms GrowthSearchChecker.overlapEligible_antitone
#print axioms GrowthSearchChecker.coverPrune_sound
#print axioms GrowthSearchChecker.prunedExcludes_sound
