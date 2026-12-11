import LeanQEC.Stabilizer.GrowthSearchMoore

set_option maxRecDepth 100000
namespace GrowthSearchMooreTests
open SimpleGraph

/-- The finite witness really uses diameter seven, not six. -/
example : (GrowthSearchMooreTree.route 14 22).length = 8 := by decide

/-- K4 exercises the cubic short-cycle conclusion. -/
theorem complete_four_cycle :
    ∃ a : Fin 4, ∃ c : (⊤ : SimpleGraph (Fin 4)).Walk a a,
      c.IsCycle ∧ c.length ≤ 7 := by
  apply GrowthSearchMoore.exists_short_cycle
  · intro v
    simp
  · decide

/-- A single edge cannot satisfy the branching premise. -/
example : ¬ (∀ v : Fin 2, 3 ≤ (⊤ : SimpleGraph (Fin 2)).degree v) := by
  simp

end GrowthSearchMooreTests
#print axioms GrowthSearchMooreTests.complete_four_cycle
