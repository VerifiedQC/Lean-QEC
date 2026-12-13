import LeanQEC.Stabilizer.GrowthSearchRootFilter
namespace GrowthSearchSparse.RootFilterTests
open GrowthSearchMask GrowthSearchBounds GrowthSearchChecker

def tables : Tables 3 1 1 :=
  ⟨fun _ => 7, fun _ => 7, fun _ => 1, fun _ => [0,1,2],
   fun _ => [0], fun _ => [0], fun _ => 3⟩
def good : Root 3 1 := ⟨1, 0, 1⟩
def excessive : Root 3 1 := ⟨3, 0, 0⟩
def badSyndrome : Root 3 1 := ⟨1, 0, 0⟩
example : rootCheck tables good.chosen good.forbidden good.syndrome = true := by decide
example : rootCheck tables excessive.chosen excessive.forbidden excessive.syndrome = false := by decide
example : rootCheck tables badSyndrome.chosen badSyndrome.forbidden badSyndrome.syndrome = false := by decide
/-- The malformed-syndrome root fails the separate premise; it cannot be dropped
under a claim that it only violates the minimum-weight overlap bound. -/
example : ¬ (∀ i, badSyndrome.syndrome.getLsbD i.val =
    oddOverlap (tables.rows i) badSyndrome.chosen) := by decide

example (K S : Submodule (ZMod 2) (Fin 3 → ZMod 2)) (hSK : S ≤ K)
    (hstabs : ∀ i, vector (tables.stabs i) ∈ S)
    (x : Fin 3 → ZMod 2) (hx : MinimalLogical K S x) :
    ¬ Compatible excessive.toNode (support x) := by
  intro hc
  have h := rootCheck_of_minimal_compatible tables K S hSK hstabs excessive x hx hc (by decide)
  change false = true at h
  contradiction
end GrowthSearchSparse.RootFilterTests
