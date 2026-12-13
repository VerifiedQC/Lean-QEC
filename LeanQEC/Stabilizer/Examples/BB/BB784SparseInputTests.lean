import LeanQEC.Stabilizer.Examples.BB.BB784SparseInput

/-! Negative controls for the concrete input bridge, not search evaluations. -/
open GrowthSearchSparse GrowthSearchMask BB784SparseInput

private def corruptedTables : Tables 784 392 392 :=
  { tables with rows := fun i =>
      if i = 0 then tables.rows i ^^^ singleton (0 : Fin 784) else tables.rows i }

example : corruptedTables.check = false := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 100000 in
      native_decide

example : vector (tables.rows 0 ^^^ singleton (0 : Fin 784)) ≠ BB784_Z 0 := by
  native_decide

-- The sector label denotes the logical operator type, not the check matrix.
example : vector (tables.rows 0) ≠ BB784_X 0 := by
  native_decide
