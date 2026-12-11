import LeanQEC.Stabilizer.CSS
import LeanQEC.LinearAlgebra.DistanceLB

/-! Backend-independent distance certificates.

A search backend must establish a universal exclusion statement, not merely return
an unchecked Boolean. Upper bounds carry a vector and a dual vector: their odd
pairing certifies that the proposed logical operator is outside the stabilizer
row space, without assuming a precomputed kernel basis is complete.
-/

namespace DistanceCertificate

/-- The contract for any sector lower-bound backend. -/
def SectorLowerBound {n r s : ℕ}
    (checks : Matrix (Fin r) (Fin n) (ZMod 2))
    (stabilizers : Matrix (Fin s) (Fin n) (ZMod 2)) (d : ℕ) : Prop :=
  ∀ x, x ∈ LinearMap.ker checks.toLin' → x ∉ stabilizers.rowSpace →
    d ≤ hammingNorm x

/-- A locally checkable upper-bound witness, using an odd dual pairing. -/
structure SectorWitness {n r s : ℕ}
    (checks : Matrix (Fin r) (Fin n) (ZMod 2))
    (stabilizers : Matrix (Fin s) (Fin n) (ZMod 2)) (d : ℕ) where
  logical : Fin n → ZMod 2
  dual : Fin n → ZMod 2
  syndrome_zero : ∀ i, checks i ⬝ᵥ logical = 0
  dual_syndrome_zero : ∀ i, stabilizers i ⬝ᵥ dual = 0
  pairing_one : dual ⬝ᵥ logical = 1
  weight_eq : hammingNorm logical = d

private lemma min_fallback_le {s : Finset ℕ} {a fallback : ℕ} (ha : a ∈ s) :
    (match s.min with | none => fallback | some b => b) ≤ a := by
  have hle := Finset.min_le ha
  cases h : s.min with
  | top =>
    rw [h] at hle
    exact (WithTop.not_top_le_coe a hle).elim
  | coe b =>
    rw [h] at hle
    exact WithTop.coe_le_coe.mp hle

lemma sector_distance_le {n r s : ℕ}
    {checks : Matrix (Fin r) (Fin n) (ZMod 2)}
    {stabilizers : Matrix (Fin s) (Fin n) (ZMod 2)}
    {x : Fin n → ZMod 2} (hx : x ∈ LinearMap.ker checks.toLin')
    (hn : x ∉ stabilizers.rowSpace) :
    min_weight_ker_not_mem_rowspace checks stabilizers ≤ hammingNorm x := by
  classical
  unfold min_weight_ker_not_mem_rowspace
  apply min_fallback_le
  apply Finset.mem_image.mpr
  refine ⟨x, ?_, rfl⟩
  simpa only [Set.mem_toFinset, Set.mem_diff, SetLike.mem_coe] using And.intro hx hn


lemma SectorWitness.upper_bound {n r s d : ℕ}
    {checks : Matrix (Fin r) (Fin n) (ZMod 2)}
    {stabilizers : Matrix (Fin s) (Fin n) (ZMod 2)}
    (w : SectorWitness checks stabilizers d) :
    min_weight_ker_not_mem_rowspace checks stabilizers ≤ d := by
  rw [← w.weight_eq]
  apply sector_distance_le
  · exact (mem_ker_iff_dotProd_rows_eq_zero _ _).mpr w.syndrome_zero
  · apply (not_mem_rowspace_iff_exists_mem_ker _ _).mpr
    exact ⟨w.dual, (mem_ker_iff_dotProd_rows_eq_zero _ _).mpr w.dual_syndrome_zero,
      w.pairing_one⟩

/-- Both sectors must be excluded below the claimed lower bound. -/
theorem css_lower_bound {n r s d : ℕ} (C : CSS_pair n r s)
    (hd : d ≤ n + 1)
    (hz : SectorLowerBound C.H₁ C.H₂ d)
    (hx : SectorLowerBound C.H₂ C.H₁ d) :
    d ≤ C.toBSM.distance (Nat.add_pos_left C.nt₁ _) := by
  rw [CSS.toBSM_dist_eq]
  exact le_min (MWK_ge _ _ _ hd hx) (MWK_ge _ _ _ hd hz)

/-- One matching logical witness suffices for the upper bound on the full code. -/
theorem css_exact_of_z_witness {n r s d : ℕ} (C : CSS_pair n r s)
    (lower : d ≤ C.toBSM.distance (Nat.add_pos_left C.nt₁ _))
    (w : SectorWitness C.H₁ C.H₂ d) :
    C.toBSM.distance (Nat.add_pos_left C.nt₁ _) = d := by
  apply Nat.le_antisymm _ lower
  rw [CSS.toBSM_dist_eq]
  exact le_trans (min_le_right _ _) w.upper_bound

/-- Symmetric upper-bound interface for a witness in the other sector. -/
theorem css_exact_of_x_witness {n r s d : ℕ} (C : CSS_pair n r s)
    (lower : d ≤ C.toBSM.distance (Nat.add_pos_left C.nt₁ _))
    (w : SectorWitness C.H₂ C.H₁ d) :
    C.toBSM.distance (Nat.add_pos_left C.nt₁ _) = d := by
  apply Nat.le_antisymm _ lower
  rw [CSS.toBSM_dist_eq]
  exact le_trans (min_le_left _ _) w.upper_bound

/-- Preserve the quantum stabilizer semantics, not only the binary matrix distance. -/
theorem css_stabilizer_exact {n r s d : ℕ} (C : CSS_pair n r s)
    (h : C.toBSM.distance (Nat.add_pos_left C.nt₁ _) = d) :
    C.toStabCode.distance = d := by
  rw [CSS_pair.toStabCode,
    cssStabCode_distance C.H₁ C.H₂ C.orth (Nat.add_pos_left C.nt₁ _)]
  exact h

end DistanceCertificate
