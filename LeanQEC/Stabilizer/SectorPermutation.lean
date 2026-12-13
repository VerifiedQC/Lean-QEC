import LeanQEC.Stabilizer.DistanceCertificate

/-! Transport sector-distance lower bounds along an involutive coordinate
permutation. Matrix identities are explicit hypotheses, independently checkable
for each concrete code. -/
namespace SectorPermutation

variable {n r s : ℕ}

def permute (p : Fin n → Fin n) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun x := fun q => x (p q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem weight_preserved (p : Fin n → Fin n) (hp : Function.Involutive p)
    (x : Fin n → ZMod 2) : hammingNorm (permute p x) = hammingNorm x := by
  unfold hammingNorm
  apply Finset.card_bij (fun q _ => p q)
  · intro q hq
    simpa [permute] using hq
  · intro a _ b _ hab
    exact hp.injective hab
  · intro q hq
    refine ⟨p q, ?_, hp q⟩
    simpa [permute, hp q] using hq

theorem rowspace_transport
    (S₁ : Matrix (Fin s) (Fin n) (ZMod 2))
    (S₂ : Matrix (Fin r) (Fin n) (ZMod 2))
    (p : Fin n → Fin n) (rows : Fin s → Fin r)
    (hrows : ∀ i q, S₁ i (p q) = S₂ (rows i) q)
    (x : Fin n → ZMod 2) (hx : x ∈ S₁.rowSpace) :
    permute p x ∈ S₂.rowSpace := by
  have hle : S₁.rowSpace ≤ S₂.rowSpace.comap (permute p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change permute p (S₁ i) ∈ S₂.rowSpace
    have he : permute p (S₁ i) = S₂ (rows i) := funext (hrows i)
    rw [he]
    exact Matrix.row_mem_rowSpace
  exact hle hx

theorem kernel_transport
    (H₁ : Matrix (Fin r) (Fin n) (ZMod 2))
    (H₂ : Matrix (Fin s) (Fin n) (ZMod 2))
    (p : Fin n → Fin n) (hp : Function.Involutive p) (rows : Fin s → Fin r)
    (hrows : ∀ i q, H₂ i (p q) = H₁ (rows i) q)
    (x : Fin n → ZMod 2) (hx : x ∈ LinearMap.ker H₁.toLin') :
    permute p x ∈ LinearMap.ker H₂.toLin' := by
  apply (mem_ker_iff_dotProd_rows_eq_zero H₂ _).mpr
  intro i
  let e : Fin n ≃ Fin n := ⟨p, p, hp, hp⟩
  have hsum := e.sum_comp (fun q => H₂ i q * x (p q))
  change (∑ q, H₂ i q * x (p q)) = 0
  rw [← hsum]
  change (∑ q, H₂ i (p q) * x (p (p q))) = 0
  simp only [show ∀ q, p (p q) = q from hp, hrows]
  exact (mem_ker_iff_dotProd_rows_eq_zero H₁ x).mp hx (rows i)

/-- Transfer a lower bound from one sector to another. Row maps need not be
bijective: containment in the required direction suffices. -/
theorem lower_bound_transport {r₁ r₂ s₁ s₂ : ℕ}
    (H₁ : Matrix (Fin r₁) (Fin n) (ZMod 2))
    (S₁ : Matrix (Fin s₁) (Fin n) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n) (ZMod 2))
    (S₂ : Matrix (Fin s₂) (Fin n) (ZMod 2))
    (p : Fin n → Fin n) (hp : Function.Involutive p)
    (checkRows : Fin r₁ → Fin r₂) (stabRows : Fin s₁ → Fin s₂)
    (hchecks : ∀ i q, H₁ i (p q) = H₂ (checkRows i) q)
    (hstabs : ∀ i q, S₁ i (p q) = S₂ (stabRows i) q)
    (d : ℕ) (h : DistanceCertificate.SectorLowerBound H₁ S₁ d) :
    DistanceCertificate.SectorLowerBound H₂ S₂ d := by
  intro x hxK hxS
  have hK := kernel_transport H₂ H₁ p hp checkRows hchecks x hxK
  have hS : permute p x ∉ S₁.rowSpace := by
    intro hin
    have ht := rowspace_transport S₁ S₂ p stabRows hstabs (permute p x) hin
    have he : permute p (permute p x) = x := by
      ext q
      exact congrArg x (hp q)
    exact hxS (he ▸ ht)
  have hw := h (permute p x) hK hS
  rwa [weight_preserved p hp x] at hw

end SectorPermutation
#print axioms SectorPermutation.lower_bound_transport
