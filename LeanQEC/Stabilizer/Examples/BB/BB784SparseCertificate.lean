import LeanQEC.Stabilizer.Examples.BB.BB784SparseBasis
import LeanQEC.Stabilizer.Examples.BB.BB784Symmetry

/-! Conditional assembly for the concrete BB784 sparse checker. Neither coverage
of a short-cycle root family nor full search acceptance is proved here. -/
namespace BB784SparseCertificate
open GrowthSearchBounds GrowthSearchChecker GrowthSearchSparse

/-- Commutativity places every X stabilizer in the kernel of the Z checks. -/
theorem stabilizers_in_kernel :
    BB784_X.rowSpace ≤ LinearMap.ker BB784_Z.toLin' := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply (mem_ker_iff_dotProd_rows_eq_zero BB784_Z _).mpr
  intro j
  rw [dotProduct_comm]
  exact BB784_orth i j

/-- Explicit coverage obligation for a supplied root family; this is a definition,
not a claim that the diagnostic cycle representatives cover all logical supports. -/
def Covers (distance : Nat) (roots : List (Root 784 392)) : Prop :=
  ∀ x, MinimalLogical (LinearMap.ker BB784_Z.toLin') BB784_X.rowSpace x →
    hammingNorm x < distance →
    ∃ root ∈ roots.map Root.toNode, Compatible root (support x)

/-- Concrete matrix and reducer premises are discharged. Coverage and complete
acceptance remain explicit hypotheses, for exactly the same root list. -/
theorem sector_lower_bound (distance fuel : Nat) (roots : List (Root 784 392))
    (coverage : Covers distance roots)
    (accepted : sharedRoots BB784SparseInput.tables BB784SparseBasis.basis
      distance fuel roots = true) :
    DistanceCertificate.SectorLowerBound BB784_Z BB784_X distance := by
  exact GrowthSearchCertificate.rootsCertificate_sound BB784_Z BB784_X
    (GrowthSearchPacked.reducerVectors BB784SparseBasis.basis)
    stabilizers_in_kernel BB784SparseBasis.basis_mem_rowSpace distance fuel
    (roots.map Root.toNode) coverage
    (BB784SparseInput.sharedRoots_certificate BB784SparseBasis.basis
      distance fuel roots accepted)

/-- This remains conditional: no BB784 lower bound follows until both supplied
hypotheses have been proved. The existing parity lemma upgrades 23 to 24. -/
theorem distance_eq_24 (fuel : Nat) (roots : List (Root 784 392))
    (coverage : Covers 23 roots)
    (accepted : sharedRoots BB784SparseInput.tables BB784SparseBasis.basis
      23 fuel roots = true) :
    BB784_css.toBSM.distance (by norm_num) = 24 := by
  apply BB784_distance_eq_24_of_sector_lower23
  exact (BB784_sector_lower_bound_iff 23).mpr
    (sector_lower_bound 23 fuel roots coverage accepted)

end BB784SparseCertificate
#print axioms BB784SparseCertificate.stabilizers_in_kernel
#print axioms BB784SparseCertificate.sector_lower_bound
#print axioms BB784SparseCertificate.distance_eq_24
