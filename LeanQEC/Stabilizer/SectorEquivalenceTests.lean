import LeanQEC.Stabilizer.SectorEquivalence
namespace SectorPermutation.EquivalenceTests

def cycle : Fin 3 ≃ Fin 3 := Equiv.addRight 1
def checks : Matrix (Fin 3) (Fin 3) (ZMod 2) := 1
example : ¬ Function.Involutive cycle := by unfold Function.Involutive; decide
example : ∀ i q, checks (cycle i) (cycle q) = checks i q := by decide
example (x : Fin 3 → ZMod 2) (hx : x ∈ LinearMap.ker checks.toLin') :
    permute cycle x ∈ LinearMap.ker checks.toLin' := by
  exact kernel_transport_equiv checks checks cycle cycle
    (inverse_rows checks cycle cycle (by decide)) x hx
example (x : Fin 3 → ZMod 2) : hammingNorm (permute cycle x) = hammingNorm x :=
  weight_preserved_equiv cycle x
/-- A column shift without the matching row shift is not a matrix symmetry. -/
example : ¬ (∀ i q, checks i (cycle q) = checks i q) := by decide
end SectorPermutation.EquivalenceTests
