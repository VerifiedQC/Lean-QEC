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

end GrowthSearchSparse
#print axioms GrowthSearchSparse.eligible_refines
#print axioms GrowthSearchSparse.add_valid

#print axioms GrowthSearchSparse.add_valid_of_sparse
