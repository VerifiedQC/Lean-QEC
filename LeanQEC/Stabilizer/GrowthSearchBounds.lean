import LeanQEC.Stabilizer.DistanceCertificate

/-! General algebraic reductions for a future structured distance checker.
This file does not certify a concrete distance lower bound.
-/
namespace GrowthSearchBounds
open Finset

lemma sum_eq_weight {n : ℕ} (x : Fin n → ZMod 2) :
    ∑ i, x i = (hammingNorm x : ZMod 2) := by
  calc
    ∑ i, x i = ∑ i, if x i ≠ 0 then (1 : ZMod 2) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      have hbit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
        intro z
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hbit (x i) with h | h
      · rw [h]; simp
      · rw [h]; simp
    _ = ((Finset.univ.filter (fun i => x i ≠ 0)).card : ZMod 2) := by
      rw [← Finset.sum_filter]
      simp
    _ = (hammingNorm x : ZMod 2) := by simp [hammingNorm]

/-- If the sum of check rows is all ones, kernel vectors have even weight. -/
theorem kernel_weight_even {n r : ℕ}
    (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (columns_odd : ∀ j, ∑ i, H i j = 1)
    (x : Fin n → ZMod 2) (hx : x ∈ LinearMap.ker H.toLin') :
    Even (hammingNorm x) := by
  have hrows := (mem_ker_iff_dotProd_rows_eq_zero H x).mp hx
  have hsum : (∑ i, ∑ j, H i j * x j) = 0 := by
    change (∑ i, H i ⬝ᵥ x) = 0
    simp [hrows]
  rw [Finset.sum_comm] at hsum
  simp_rw [← Finset.sum_mul, columns_odd, one_mul] at hsum
  rw [sum_eq_weight] at hsum
  exact ZMod.natCast_eq_zero_iff_even.mp hsum

/-- The support of a binary vector. -/
def support {n : ℕ} (x : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i ≠ 0)

lemma support_add {n : ℕ} (x y : Fin n → ZMod 2) :
    support (x + y) = (support x \ support y) ∪ (support y \ support x) := by
  ext i
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_sdiff, Pi.add_apply]
  have hb : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
    intro z
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hb (x i) with hx | hx <;> rcases hb (y i) with hy | hy <;>
    norm_num [hx, hy] <;> decide

lemma weight_add_overlap {n : ℕ} (x y : Fin n → ZMod 2) :
    hammingNorm (x + y) + 2 * (support x ∩ support y).card =
      hammingNorm x + hammingNorm y := by
  have hd : Disjoint (support x \ support y) (support y \ support x) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have hx := Finset.card_sdiff_add_card_inter (support x) (support y)
  have hy := Finset.card_sdiff_add_card_inter (support y) (support x)
  rw [Finset.inter_comm (support y) (support x)] at hy
  change (support (x + y)).card + 2 * _ = (support x).card + (support y).card
  rw [support_add, Finset.card_union_of_disjoint hd]
  omega

/-- Minimum-weight representatives cannot overlap a stabilizer in more than
half of that stabilizer's support. The minimality hypothesis is explicit. -/
theorem overlap_bound {n : ℕ} (x s : Fin n → ZMod 2)
    (minimal : hammingNorm x ≤ hammingNorm (x + s)) :
    2 * (support x ∩ support s).card ≤ hammingNorm s := by
  have h := weight_add_overlap x s
  omega

/-- Adding a stabilizer preserves a nonzero logical coset. -/
theorem add_stabilizer_nontrivial {n : ℕ}
    (S : Submodule (ZMod 2) (Fin n → ZMod 2))
    (x s : Fin n → ZMod 2) (hx : x ∉ S) (hs : s ∈ S) :
    x + s ∉ S := by
  intro h
  have hz := S.sub_mem h hs
  simpa using hx (by simpa using hz)


/-- A minimum-weight vector among all nontrivial logical vectors. -/
def MinimalLogical {n : ℕ}
    (K S : Submodule (ZMod 2) (Fin n → ZMod 2)) (x : Fin n → ZMod 2) : Prop :=
  x ∈ K ∧ x ∉ S ∧ ∀ y, y ∈ K → y ∉ S → hammingNorm x ≤ hammingNorm y

/-- Every counterexample to a distance bound has a minimum-weight representative. -/
theorem exists_minimal_logical {n : ℕ}
    (K S : Submodule (ZMod 2) (Fin n → ZMod 2))
    (x : Fin n → ZMod 2) (hxK : x ∈ K) (hxS : x ∉ S) :
    ∃ y, MinimalLogical K S y ∧ hammingNorm y ≤ hammingNorm x := by
  classical
  have hex : ∃ w : ℕ, ∃ y, y ∈ K ∧ y ∉ S ∧ hammingNorm y = w :=
    ⟨hammingNorm x, x, hxK, hxS, rfl⟩
  obtain ⟨y, hyK, hyS, hyW⟩ := Nat.find_spec hex
  have hmin : ∀ z, z ∈ K → z ∉ S → hammingNorm y ≤ hammingNorm z := by
    intro z hzK hzS
    rw [hyW]
    exact Nat.find_min' hex ⟨z, hzK, hzS, rfl⟩
  exact ⟨y, ⟨hyK, hyS, hmin⟩, hmin x hxK hxS⟩

/-- The overlap pruning rule applies to every stabilizer, not just generator rows. -/
theorem minimal_logical_overlap {n : ℕ}
    (K S : Submodule (ZMod 2) (Fin n → ZMod 2)) (hSK : S ≤ K)
    (x : Fin n → ZMod 2) (hx : MinimalLogical K S x)
    (s : Fin n → ZMod 2) (hs : s ∈ S) :
    2 * (support x ∩ support s).card ≤ hammingNorm s := by
  apply overlap_bound
  exact hx.2.2 (x + s) (K.add_mem hx.1 (hSK hs))
    (add_stabilizer_nontrivial S x s hx.2.1 hs)


/-- A minimum logical support contains no nonempty proper zero-syndrome support.
This is the algebraic prerequisite for connected-support/cycle-root coverage. -/
theorem minimal_logical_no_proper_kernel_support {n : ℕ}
    (K S : Submodule (ZMod 2) (Fin n → ZMod 2)) (hSK : S ≤ K)
    (x : Fin n → ZMod 2) (hx : MinimalLogical K S x)
    (y : Fin n → ZMod 2) (hyK : y ∈ K)
    (hy : support y ⊂ support x) : y = 0 := by
  have hlt : hammingNorm y < hammingNorm x := Finset.card_lt_card hy
  have hyS : y ∈ S := by
    by_contra hn
    exact (Nat.not_le_of_lt hlt) (hx.2.2 y hyK hn)
  have hov := minimal_logical_overlap K S hSK x hx y hyS
  rw [Finset.inter_eq_right.mpr hy.1] at hov
  have hz : hammingNorm y = 0 := by
    change 2 * hammingNorm y ≤ hammingNorm y at hov
    omega
  exact hammingNorm_eq_zero.mp hz

end GrowthSearchBounds
#print axioms GrowthSearchBounds.kernel_weight_even

#print axioms GrowthSearchBounds.overlap_bound
#print axioms GrowthSearchBounds.add_stabilizer_nontrivial

#print axioms GrowthSearchBounds.exists_minimal_logical
#print axioms GrowthSearchBounds.minimal_logical_overlap

#print axioms GrowthSearchBounds.minimal_logical_no_proper_kernel_support
