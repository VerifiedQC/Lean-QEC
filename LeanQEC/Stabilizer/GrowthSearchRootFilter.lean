import LeanQEC.Stabilizer.GrowthSearchSparseRoots
import LeanQEC.Stabilizer.GrowthSearchBounds

/-! Safe removal of roots violating a stabilizer half-overlap constraint.
The syndrome premise is separate: malformed syndromes cannot be silently removed
from a claimed covering family. -/
namespace GrowthSearchSparse
open GrowthSearchMask GrowthSearchBounds GrowthSearchChecker
variable {n r t : ℕ}

lemma support_vector (b : BitVec n) : support (vector b) = decode b := by
  ext q
  simp [support, vector]

lemma weight_vector (b : BitVec n) : hammingNorm (vector b) = count b := by
  rw [count_eq_card]
  change (support (vector b)).card = _
  rw [support_vector]

theorem rootCheck_of_minimal_compatible (d : Tables n r t)
    (K S : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hSK : S ≤ K) (hstabs : ∀ i, vector (d.stabs i) ∈ S)
    (a : Root n r) (x : Fin n → ZMod 2) (hx : MinimalLogical K S x)
    (hc : Compatible a.toNode (support x))
    (hs : ∀ i, a.syndrome.getLsbD i.val = oddOverlap (d.rows i) a.chosen) :
    rootCheck d a.chosen a.forbidden a.syndrome = true := by
  apply decide_eq_true
  refine ⟨?_, hs⟩
  intro i
  have hb := minimal_logical_overlap K S hSK x hx (vector (d.stabs i)) (hstabs i)
  rw [support_vector, weight_vector] at hb
  rw [count_and]
  have hsub : decode a.chosen ∩ decode (d.stabs i) ⊆ support x ∩ decode (d.stabs i) :=
    Finset.inter_subset_inter_right hc.1
  exact le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)) hb

/-- Filtering invalid overlap roots keeps every root compatible with a minimum
logical vector, provided all candidate syndromes were independently correct. -/
theorem compatible_mem_filter (d : Tables n r t)
    (K S : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hSK : S ≤ K) (hstabs : ∀ i, vector (d.stabs i) ∈ S)
    (roots : List (Root n r))
    (syndromes : ∀ a ∈ roots, ∀ i,
      a.syndrome.getLsbD i.val = oddOverlap (d.rows i) a.chosen)
    (x : Fin n → ZMod 2) (hx : MinimalLogical K S x)
    (a : Root n r) (ha : a ∈ roots) (hc : Compatible a.toNode (support x)) :
    a ∈ roots.filter (fun a => rootCheck d a.chosen a.forbidden a.syndrome) := by
  exact List.mem_filter.mpr ⟨ha,
    rootCheck_of_minimal_compatible d K S hSK hstabs a x hx hc (syndromes a ha)⟩

end GrowthSearchSparse
#print axioms GrowthSearchSparse.rootCheck_of_minimal_compatible
#print axioms GrowthSearchSparse.compatible_mem_filter
