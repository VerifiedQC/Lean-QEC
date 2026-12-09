import LeanQEC.Stabilizer.DistanceCertificate

/-! General parity reduction for a future structured distance checker.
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

end GrowthSearchBounds
#print axioms GrowthSearchBounds.kernel_weight_even
