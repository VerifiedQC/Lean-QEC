import LeanQEC.Stabilizer.GrowthSearchCyclePruning
namespace GrowthSearchCycleEnumerationTests
open GrowthSearchIncidence CycleEnumeration

def triangleChecks (v : Fin 3) : List (Fin 3) := [v, v+2]
def triangleBits (r : Fin 3) : List (Fin 3) := [r, r+1]
def start : Trace (Fin 3) (Fin 3) := ⟨0,0,[0],[]⟩

/-- Both directed orientations appear, without repeating vertices or checks. -/
example : (cycles triangleChecks triangleBits (sparseGuard triangleChecks triangleBits) 6 start).map
    Trace.bits = [[0,1,2],[0,2,1]] := by decide

/-- Insufficient fuel and a rejecting guard do not imply coverage. -/
example : (cycles triangleChecks triangleBits (fun _ => true) 1 start).length = 0 := by decide
example : (cycles triangleChecks triangleBits (fun _ => false) 6 start).length = 0 := by decide

/-- Three bits sharing one check are not an incidence cycle. -/
example : (cycles (fun _ : Fin 3 => [(0 : Fin 1)]) (fun _ : Fin 1 => ([0,1,2] : List (Fin 3)))
    (fun _ => true) 6 (⟨0,0,[0],[]⟩ : Trace (Fin 3) (Fin 1))).length = 0 := by decide

/-- A new endpoint sharing a check with a strict interior vertex is pruned. -/
example : sparseGuard (fun _ : Fin 4 => [(0 : Fin 1)])
    (fun _ : Fin 1 => ([1,3] : List (Fin 4))) (⟨0,3,[0,1,2,3],[]⟩ : Trace (Fin 4) (Fin 1)) = false := by decide

/-- The start vertex is allowed, so a legitimate closing edge is not pruned. -/
example : sparseGuard (fun _ : Fin 4 => [(0 : Fin 1)])
    (fun _ : Fin 1 => ([0,3] : List (Fin 4))) (⟨0,3,[0,1,2,3],[]⟩ : Trace (Fin 4) (Fin 1)) = true := by decide
end GrowthSearchCycleEnumerationTests
