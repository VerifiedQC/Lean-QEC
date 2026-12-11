import LeanQEC.Stabilizer.Examples.BB.BB784SparseCertificate
import LeanQEC.Stabilizer.Examples.BB.BB784Translation
import LeanQEC.Stabilizer.GrowthSearchOrbitCertificate

/-! Conditional BB784 assembly modulo verified translations. This does not
establish that the diagnostic short-cycle roots cover minimum logical supports,
nor that any full root family has been accepted by the checker. -/
namespace BB784OrbitCertificate
open GrowthSearchBounds GrowthSearchChecker GrowthSearchSparse

/-- The same roots must cover a translated minimum logical support and be
accepted by the concrete checker. The 736-root coverage is still outstanding. -/
def Covers (distance : Nat) (roots : List (Root 784 392)) : Prop :=
  ∀ x, MinimalLogical (LinearMap.ker BB784_Z.toLin') BB784_X.rowSpace x →
    hammingNorm x < distance →
    ∃ g root, root ∈ roots.map Root.toNode ∧
      Compatible root (support (BB784Translation.move g x))

theorem sector_lower_bound (distance fuel : Nat) (roots : List (Root 784 392))
    (coverage : Covers distance roots)
    (accepted : sharedRoots BB784SparseInput.tables BB784SparseBasis.basis
      distance fuel roots = true) :
    DistanceCertificate.SectorLowerBound BB784_Z BB784_X distance := by
  exact GrowthSearchCertificate.rootsCertificate_sound_of_transported_coverage
    BB784_Z BB784_X (GrowthSearchPacked.reducerVectors BB784SparseBasis.basis)
    BB784SparseCertificate.stabilizers_in_kernel BB784SparseBasis.basis_mem_rowSpace
    BB784Translation.move BB784Translation.move_kernel
    BB784Translation.move_stabilizer_reflect BB784Translation.move_weight
    distance fuel (roots.map Root.toNode) coverage
    (BB784SparseInput.sharedRoots_certificate BB784SparseBasis.basis
      distance fuel roots accepted)

theorem distance_eq_24 (fuel : Nat) (roots : List (Root 784 392))
    (coverage : Covers 23 roots)
    (accepted : sharedRoots BB784SparseInput.tables BB784SparseBasis.basis
      23 fuel roots = true) :
    BB784_css.toBSM.distance (by norm_num) = 24 := by
  apply BB784_distance_eq_24_of_sector_lower23
  exact (BB784_sector_lower_bound_iff 23).mpr
    (sector_lower_bound 23 fuel roots coverage accepted)

end BB784OrbitCertificate
#print axioms BB784OrbitCertificate.sector_lower_bound
#print axioms BB784OrbitCertificate.distance_eq_24
