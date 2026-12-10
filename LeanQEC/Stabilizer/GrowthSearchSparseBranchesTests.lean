import LeanQEC.Stabilizer.GrowthSearchSparseBranches

namespace GrowthSearchSparse.BranchTests

def tables : Tables 3 1 1 where
  rows := fun _ => 0b101
  stabs := fun _ => 0b011
  columns := ![1, 0, 1]
  rowBits := fun _ => [0, 2]
  checkIncident := fun q => if q = 1 then [] else [0]
  stabIncident := fun q => if q = 2 then [] else [0]
  weights := fun _ => 2

def root : RuntimeState 3 1 1 := rootState tables 0 0 0

/-- Siblings share the original support; later siblings forbid earlier choices. -/
example : (branches tables root [0, 2]).map (fun s => s.overlap.chosen) = [1, 4] := by decide
example : (branches tables root [0, 2]).map (fun s => s.overlap.forbidden) = [0, 1] := by decide
example : ∀ s ∈ branches tables root [0, 2], RuntimeValid tables.rows tables.stabs s := by
  apply eligible_branches_valid tables (tables.check_sound (by decide)) root
    (rootCheck_sound tables 0 0 0 (by decide)) [0, 2]
  decide

/-- These toy callbacks test counting/short-circuit behavior, not a code bound. -/
example : run tables (fun s => decide (s.overlap.size > 0)) (fun _ => false)
    (fun _ => [0, 2]) 1 root = (true, 3) := by decide
example : run tables (fun _ => false) (fun _ => true)
    (fun _ => [0, 2]) 1 root = (false, 1) := by decide
example : run tables (fun _ => false) (fun _ => false)
    (fun _ => [0, 2]) 1 root = (false, 2) := by decide
example : run tables (fun _ => false) (fun _ => false)
    (fun _ => [0, 2]) 0 root = (false, 1) := by decide

end GrowthSearchSparse.BranchTests
