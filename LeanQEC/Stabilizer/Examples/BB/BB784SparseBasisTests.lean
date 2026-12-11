import LeanQEC.Stabilizer.Examples.BB.BB784SparseBasis
open GrowthSearchReducerCertificate BB784SparseBasis

set_option maxRecDepth 100000
example : entries.length = 380 := by decide

private def damaged : List (Entry 784 392) :=
  entries.mapIdx (fun i e => if i = 0 then { e with row := e.row ^^^ 1 } else e)

example : check BB784SparseInput.tables.stabs damaged = false := by
  set_option maxHeartbeats 0 in native_decide
