import LeanQEC.Stabilizer.GrowthSearchSparseInput

namespace GrowthSearchSparse.InputTests

def tables : Tables 3 1 1 where
  rows := fun _ => 0b101
  stabs := fun _ => 0b011
  columns := ![1, 0, 1]
  rowBits := fun _ => [0, 2]
  checkIncident := fun q => if q = 1 then [] else [0]
  stabIncident := fun q => if q = 2 then [] else [0]
  weights := fun _ => 2

example : tables.check = true := by decide
example : (prepare tables 0b001 0 1).isSome = true := by decide
example : (prepare tables 0b001 0 0).isNone = true := by decide
example : (prepare tables 0b011 0 1).isNone = true := by decide

/-- Missing support, duplicate check entries, wrong weights, and a wrong
transpose column are all rejected before the executor can use them. -/
example : ({ tables with rowBits := fun _ => [0] }).check = false := by decide
example : ({ tables with checkIncident := fun _ => [0, 0] }).check = false := by decide
example : ({ tables with weights := fun _ => 3 }).check = false := by decide
example : ({ tables with columns := fun _ => 0 }).check = false := by decide
example : (prepare { tables with columns := fun _ => 0 } 0b001 0 1).isNone = true := by decide

/-- An accepted root and eligible array-materialized child carry the invariant. -/
example : RuntimeValid tables.rows tables.stabs
    (extend tables 2 (rootState tables 0b001 0 1)) := by
  apply extend_valid tables (tables.check_sound (by decide))
  · exact rootCheck_sound tables 0b001 0 1 (by decide)
  · decide
example : (extend tables 2 (rootState tables 0b001 0 1)).syndrome = 0 := by decide

end GrowthSearchSparse.InputTests
