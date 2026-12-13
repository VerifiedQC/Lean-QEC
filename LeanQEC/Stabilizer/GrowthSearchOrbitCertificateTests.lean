import LeanQEC.Stabilizer.GrowthSearchOrbitCertificate

namespace GrowthSearchCertificate.OrbitTests
open GrowthSearchBounds

def rotate (x : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 := ![x 1, x 2, x 0]

/-- A genuine three-cycle is supported; an involution is not required. -/
example : ¬ Function.Involutive rotate := by
  unfold Function.Involutive
  decide

example (x : Fin 3 → ZMod 2)
    (hx : MinimalLogical (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) ⊥ x) :
    MinimalLogical (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) ⊥ (rotate x) := by
  apply minimalLogical_transport ⊤ ⊥ rotate (fun _ _ => Submodule.mem_top)
    (by simp only [Submodule.mem_bot]; decide) (by decide) x hx

/-- The constant-zero map fails the weight premise and cannot erase a witness. -/
example : ¬ (∀ x : Fin 3 → ZMod 2, hammingNorm (0 : Fin 3 → ZMod 2) = hammingNorm x) := by
  decide

end GrowthSearchCertificate.OrbitTests
