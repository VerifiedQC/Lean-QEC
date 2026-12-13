import LeanQEC.Stabilizer.GrowthSearchSparseAssembly
import LeanQEC.Stabilizer.GrowthSearchSparseSplitTests

namespace GrowthSearchSparse.AssemblyTests
open SplitTests
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Recover a checked root certificate from two worker Booleans. -/
example : sharedRoots tables basis 3 3 [⟨1, 0, 1⟩] = true := by
  apply sharedRoots_singleton_of_splitWorkers tables basis 3 3 1 ⟨1, 0, 1⟩
    (by decide) (by decide) 2 sampleOwner (fun _ => 100)
  decide

/-- Batch assembly permits empty batches but requires the table check. -/
example : sharedRoots tables basis 3 3
    ([[], [⟨1, 0, 1⟩], [⟨2, 0, 2⟩]] : List (List (Root 7 3))).flatten = true := by
  apply sharedRoots_flatten tables basis 3 3 _ (by decide)
  decide

/-- Accepting one batch cannot hide a positive logical operator in another. -/
example : sharedRoots tables basis 4 4 [⟨1, 0, 1⟩, ⟨7, 0, 0⟩] = false := by decide

/-- Even when no states are searched, malformed tables are rejected. -/
example : sharedRoots { tables with columns := fun _ => 0 } basis 3 3 [] = false := by decide

end GrowthSearchSparse.AssemblyTests
