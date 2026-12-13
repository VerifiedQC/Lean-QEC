import LeanQEC.Stabilizer.Examples.BB.BB784Leaf

/-! Negative controls for the same executable used in the distance proof.
A small budget, an invalid position, or an incomplete search must fail. -/
open BB784Proof
example : workAt kept ⟨730, 0, 0, 0, 50000000⟩ = false := by native_decide
example : workAt kept ⟨137, 0, 0, 0, 0⟩ = false := by native_decide
example : workAt kept ⟨137, 0, 0, 0, 10000⟩ = false := by native_decide
example : workAt kept ⟨137, 0, 0, 0, 5000000⟩ = true := by native_decide
