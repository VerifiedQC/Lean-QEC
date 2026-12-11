import LeanQEC.Stabilizer.Examples.BB.BB784CycleRoots
import LeanQEC.Stabilizer.Examples.BB.BB784RootSymmetry
import LeanQEC.Stabilizer.Examples.BB.BB784SparseCertificate
import LeanQEC.Stabilizer.GrowthSearchOrbitCertificate

/-! A separate two-stage transport interface. The original RawCovers theorem
is unchanged; neither stage is assumed complete here. -/
namespace BB784ComposedCertificate
open GrowthSearchBounds GrowthSearchChecker GrowthSearchSparse

abbrev Symmetry := (Fin 28 × Fin 14) × Bool

def move (g : Symmetry × Symmetry) (x : Fin 784 → ZMod 2) :=
  BB784RootSymmetry.move g.2 (BB784RootSymmetry.move g.1 x)

theorem move_kernel (g : Symmetry × Symmetry) (x : Fin 784 → ZMod 2)
    (hx : x ∈ LinearMap.ker BB784_Z.toLin') :
    move g x ∈ LinearMap.ker BB784_Z.toLin' :=
  BB784RootSymmetry.move_kernel _ _ (BB784RootSymmetry.move_kernel _ _ hx)

theorem move_stabilizer_reflect (g : Symmetry × Symmetry) (x : Fin 784 → ZMod 2)
    (hx : move g x ∈ BB784_X.rowSpace) : x ∈ BB784_X.rowSpace :=
  BB784RootSymmetry.move_stabilizer_reflect _ _
    (BB784RootSymmetry.move_stabilizer_reflect _ _ hx)

theorem move_weight (g : Symmetry × Symmetry) (x : Fin 784 → ZMod 2) :
    hammingNorm (move g x) = hammingNorm x := by
  unfold move
  rw [BB784RootSymmetry.move_weight, BB784RootSymmetry.move_weight]

/-- The unresolved short-cycle/enumeration obligation concerns the unfiltered
family. The allowed symmetries match the archived C++ canonicalizer. -/
def RawCovers (distance : Nat) : Prop :=
  ∀ x, MinimalLogical (LinearMap.ker BB784_Z.toLin') BB784_X.rowSpace x →
    hammingNorm x < distance →
    ∃ g a, a ∈ BB784CycleRoots.raw ∧
      Compatible a.toNode (support (move g x))

/-- No covering root for a minimum logical vector can be among the six removed
roots. All raw syndromes are independently checked, not used as a filter excuse. -/
theorem filtered_coverage (distance : Nat) (coverage : RawCovers distance) :
    ∀ x, MinimalLogical (LinearMap.ker BB784_Z.toLin') BB784_X.rowSpace x →
      hammingNorm x < distance →
      ∃ g root, root ∈ BB784CycleRoots.roots.map Root.toNode ∧
        Compatible root (support (move g x)) := by
  intro x hx hw
  obtain ⟨g, a, ha, hc⟩ := coverage x hx hw
  have ht := GrowthSearchCertificate.minimalLogical_transport
    (LinearMap.ker BB784_Z.toLin') BB784_X.rowSpace (move g)
    (move_kernel g) (move_stabilizer_reflect g)
    (move_weight g) x hx
  have hstabs : ∀ i, GrowthSearchMask.vector (BB784SparseInput.tables.stabs i) ∈
      BB784_X.rowSpace := by
    intro i
    rw [show GrowthSearchMask.vector (BB784SparseInput.tables.stabs i) = BB784_X i
      from congrFun BB784SparseInput.stabs_eq_X i]
    exact Matrix.row_mem_rowSpace
  have hm := compatible_mem_filter BB784SparseInput.tables
    (LinearMap.ker BB784_Z.toLin') BB784_X.rowSpace
    BB784SparseCertificate.stabilizers_in_kernel hstabs BB784CycleRoots.raw
    BB784CycleRoots.syndromes _ ht a ha hc
  exact ⟨g, a.toNode, List.mem_map.mpr ⟨a, hm, rfl⟩, hc⟩

theorem sector_lower_bound (distance fuel : Nat) (coverage : RawCovers distance)
    (accepted : sharedRoots BB784SparseInput.tables BB784SparseBasis.basis
      distance fuel BB784CycleRoots.roots = true) :
    DistanceCertificate.SectorLowerBound BB784_Z BB784_X distance := by
  exact GrowthSearchCertificate.rootsCertificate_sound_of_transported_coverage
    BB784_Z BB784_X (GrowthSearchPacked.reducerVectors BB784SparseBasis.basis)
    BB784SparseCertificate.stabilizers_in_kernel BB784SparseBasis.basis_mem_rowSpace
    move move_kernel
    move_stabilizer_reflect move_weight
    distance fuel (BB784CycleRoots.roots.map Root.toNode)
    (filtered_coverage distance coverage)
    (BB784SparseInput.sharedRoots_certificate BB784SparseBasis.basis
      distance fuel BB784CycleRoots.roots accepted)

theorem distance_eq_24 (fuel : Nat) (coverage : RawCovers 23)
    (accepted : sharedRoots BB784SparseInput.tables BB784SparseBasis.basis
      23 fuel BB784CycleRoots.roots = true) :
    BB784_css.toBSM.distance (by norm_num) = 24 := by
  apply BB784_distance_eq_24_of_sector_lower23
  exact (BB784_sector_lower_bound_iff 23).mpr (sector_lower_bound 23 fuel coverage accepted)

end BB784ComposedCertificate
#print axioms BB784ComposedCertificate.filtered_coverage
#print axioms BB784ComposedCertificate.distance_eq_24
