import LeanQEC.Stabilizer.GrowthSearchSparseLimit
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace GrowthSearchSparse.LimitTests
open GrowthSearchMask
def rows : Fin 3 → BitVec 7 := ![85, 102, 120]
def basis : List (Fin 7 × BitVec 7) := [(0, 85), (1, 102), (3, 120)]
def tables : Tables 7 3 3 where
  rows := rows
  stabs := rows
  columns := fun q => BitVec.ofNat 3 (q.val + 1)
  rowBits := fun i => (List.finRange 7).filter (fun q => (rows i).getLsbD q.val)
  checkIncident := fun q => (List.finRange 3).filter (fun i => (rows i).getLsbD q.val)
  stabIncident := fun q => (List.finRange 3).filter (fun i => (rows i).getLsbD q.val)
  weights := fun i => count (rows i)

def roots : List (Root 7 3) :=
  (List.finRange 7).map (fun q => ⟨singleton q, 0, tables.columns q⟩)


/-- Exact boundary checks include zero allowance, zero depth fuel, successful
exclusion, and a non-exclusion branch. A smaller allowance is inconclusive. -/
example : (List.range 16).all (fun cap => (List.range 4).all (fun fuel =>
    [2, 3].all (fun budget => roots.all (fun a =>
      let s := rootState tables a.chosen a.forbidden a.syndrome
      let result := runShared tables basis budget fuel s
      decide (runLimited tables basis budget fuel cap s =
        if result.2 ≤ cap then some result else none))))) = true := by decide

/-- The allowance is shared between siblings: each child can fit separately,
but the pair cannot fit together under a single-node allowance. -/
example : allCountLimit (fun cap (_ : Nat) => if cap = 0 then none else some (true, 1))
    1 [0,1] = none := by decide
example : allCountLimit (fun cap (_ : Nat) => if cap = 0 then none else some (true, 1))
    2 [0,1] = some (true, 2) := by decide
example : allCountLimit (fun cap (a : Nat) => if cap = 0 then none else some (a != 0, 1))
    1 [0,1] = some (false, 1) := by decide
end GrowthSearchSparse.LimitTests
