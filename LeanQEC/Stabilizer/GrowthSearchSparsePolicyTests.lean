import LeanQEC.Stabilizer.GrowthSearchSparsePolicy

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace GrowthSearchSparse.PolicyTests
def tables : Tables 3 1 1 where
  rows := fun _ => 0b101
  stabs := fun _ => 0b011
  columns := ![1, 0, 1]
  rowBits := fun _ => [0, 2]
  checkIncident := fun q => if q = 1 then [] else [0]
  stabIncident := fun q => if q = 2 then [] else [0]
  weights := fun _ => 2

/-- Root input rejection must not be reported as exclusion. -/
example : checkedSearch tables [] 2 3 0 0 1 = none := by decide
example : checkedSearch tables [] 2 3 3 0 1 = none := by decide
/-- A nonzero zero-syndrome support remains a counterexample without a reducer. -/
example : (checkedSearch tables [] 2 3 4 0 1).map Prod.fst = some false := by decide
/-- The empty support cannot be pruned by the nonempty row-space rule. -/
example : (checkedSearch tables [] 0 0 0 0 0).map Prod.fst = some false := by decide
/-- Exhaustively compare both executors on every valid 3-bit cached state,
including all forbidden masks, budgets and shallow fuel values. -/
example : (List.finRange 8).all (fun chosen =>
    (List.finRange 8).all (fun forbidden =>
    (List.finRange 2).all (fun syndrome =>
    (List.finRange 4).all (fun budget =>
    (List.finRange 4).all (fun fuel =>
      match prepare tables (BitVec.ofNat 3 chosen.val) (BitVec.ofNat 3 forbidden.val)
          (BitVec.ofNat 1 syndrome.val) with
      | none => true
      | some s => decide (
        (minimalSearch tables [] budget.val fuel.val s).1 =
          (GrowthSearchPacked.minimalSearch tables.rows tables.stabs []
            budget.val fuel.val s.overlap.toPacked).1)))))) = true := by decide

end GrowthSearchSparse.PolicyTests
