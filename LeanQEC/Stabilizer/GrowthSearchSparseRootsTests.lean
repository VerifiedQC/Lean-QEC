import LeanQEC.Stabilizer.GrowthSearchSparseShared

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace GrowthSearchSparse.RootTests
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

example : tables.check = true := by decide
example : checkedRoots tables basis 3 3 roots = true := by decide
example : checkedRoots tables basis 4 4 roots = false := by decide
example : checkedRoots tables basis 3 0 roots = false := by decide
example : checkedRoots {tables with weights := fun _ => 6} basis 3 3 roots = false := by decide
example : checkedRoots tables basis 3 3 [⟨1, 0, 0⟩] = false := by decide
/-- The root-list bridge produces exactly the reference certificate. -/
example : GrowthSearchCertificate.rootsCertificate (fun i => vector (rows i))
    (fun i => vector (rows i)) (GrowthSearchPacked.reducerVectors basis)
    3 3 (roots.map Root.toNode) = true := by
  exact checkedRoots_certificate tables basis 3 3 roots (by decide)
example : sharedRoots tables basis 3 3 roots = true := by decide
example : sharedRoots tables basis 4 4 roots = false := by decide
example : (roots.map (fun a => runShared tables basis 2 3
    (rootState tables a.chosen a.forbidden a.syndrome))) =
    (roots.map (fun a => minimalSearch tables basis 2 3
    (rootState tables a.chosen a.forbidden a.syndrome))) := by decide
end GrowthSearchSparse.RootTests
