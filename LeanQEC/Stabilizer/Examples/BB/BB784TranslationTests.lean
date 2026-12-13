import LeanQEC.Stabilizer.Examples.BB.BB784Translation
open BB784Translation
set_option maxRecDepth 10000
set_option maxHeartbeats 0

example : rowStep true 391 = 13 := by decide
example : rowStep false 391 = 378 := by decide
example : columnStep true 391 = 13 := by decide
example : columnStep true 783 = 405 := by decide
example : columnStep false 783 = 770 := by decide
example : ¬ Function.Involutive (columnStep true) := by unfold Function.Involutive; decide
example : ¬ Function.Involutive (columnStep false) := by unfold Function.Involutive; decide
example (x : Fin 784 → ZMod 2) : move (0, 0) x = x := rfl
example : ∀ q, (columnStep true)^[28] q = q := by decide
example : ∀ q, (columnStep false)^[14] q = q := by decide
/-- The wraparound is local to each block; a cross-block shift is rejected. -/
example : columnStep true 391 ≠ 405 := by decide
