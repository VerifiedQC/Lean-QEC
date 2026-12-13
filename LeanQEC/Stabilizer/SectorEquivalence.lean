import LeanQEC.Stabilizer.SectorPermutation

/-! Coordinate transport for arbitrary equivalences, including non-involutive
cyclic translations. The older involutive interface is unchanged. -/
namespace SectorPermutation
variable {n r s : ℕ}

theorem weight_preserved_equiv (p : Fin n ≃ Fin n)
    (x : Fin n → ZMod 2) : hammingNorm (permute p x) = hammingNorm x := by
  unfold hammingNorm
  apply Finset.card_bij (fun q _ => p q)
  · intro q hq
    simpa [permute] using hq
  · intro a _ b _ hab
    exact p.injective hab
  · intro q hq
    refine ⟨p.symm q, ?_, p.apply_symm_apply q⟩
    simpa [permute] using hq

theorem kernel_transport_equiv
    (H₁ : Matrix (Fin r) (Fin n) (ZMod 2))
    (H₂ : Matrix (Fin s) (Fin n) (ZMod 2))
    (p : Fin n ≃ Fin n) (rows : Fin s → Fin r)
    (hrows : ∀ i q, H₂ i (p.symm q) = H₁ (rows i) q)
    (x : Fin n → ZMod 2) (hx : x ∈ LinearMap.ker H₁.toLin') :
    permute p x ∈ LinearMap.ker H₂.toLin' := by
  apply (mem_ker_iff_dotProd_rows_eq_zero H₂ _).mpr
  intro i
  have hsum := p.symm.sum_comp (fun q => H₂ i q * x (p q))
  change (∑ q, H₂ i q * x (p q)) = 0
  rw [← hsum]
  simp only [Equiv.apply_symm_apply, hrows]
  exact (mem_ker_iff_dotProd_rows_eq_zero H₁ x).mp hx (rows i)

/-- A simultaneous row/column symmetry supplies the inverse row identity. -/
theorem inverse_rows (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (p : Fin n ≃ Fin n) (rows : Fin r ≃ Fin r)
    (h : ∀ i q, H (rows i) (p q) = H i q) :
    ∀ i q, H i (p.symm q) = H (rows i) q := by
  intro i q
  simpa using (h i (p.symm q)).symm

end SectorPermutation
#print axioms SectorPermutation.weight_preserved_equiv
#print axioms SectorPermutation.kernel_transport_equiv
