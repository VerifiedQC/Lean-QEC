import LeanQEC.Stabilizer.Examples.BB.BB784RootSymmetry
import LeanQEC.Stabilizer.GrowthSearchMask
open BB784RootSymmetry GrowthSearchBounds GrowthSearchMask
set_option maxRecDepth 10000
set_option maxHeartbeats 0
example : rowReflect 1 = 13 := by decide
example : columnReflect 393 = 405 := by decide
example : coordinate ((1, 0), false) 0 = 14 := by decide
example : coordinate ((0, 1), true) 1 = 0 := by decide
/-- A +1 pullback shifts the vector support in the opposite direction. -/
example : 0 ∈ support (move ((1, 0), false) (vector (singleton (14 : Fin 784)))) := by
  rw [mem_support_move]
  decide
/-- The incorrect forward-direction interpretation would put it at 28. -/
example : 28 ∉ support (move ((1, 0), false) (vector (singleton (14 : Fin 784)))) := by
  rw [mem_support_move]
  decide
example : 1 ∈ support (move ((0, 1), true) (vector (singleton (0 : Fin 784)))) := by
  rw [mem_support_move]
  decide
