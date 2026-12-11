import LeanQEC.Stabilizer.GrowthSearchPacked
import LeanQEC.Stabilizer.GrowthSearchMaskTests

namespace GrowthSearchPacked.Tests
open GrowthSearchMask

def steaneRows : Fin 3 → BitVec 7 := ![85, 102, 120]
def steaneBasis : List (Fin 7 × BitVec 7) := [(0, 85), (1, 102), (3, 120)]

def steaneResult (budget fuel : ℕ) : Bool × ℕ :=
  allCount (fun q => minimalSearch steaneRows steaneRows steaneBasis budget fuel
    ⟨singleton q, 0⟩) (List.finRange 7)

theorem steane_excluded : (steaneResult 2 3).1 = true := by decide
theorem steane_positive : (steaneResult 3 4).1 = false := by decide
theorem steane_budget_stop : (steaneResult 2 0).1 = false := by decide

theorem steane_sum_reduces : reduce steaneBasis (85 ^^^ 102) = true := by decide

/-- The complete packed execution is linked to the reference semantics. -/
theorem steane_refinement (q : Fin 7) :
    (minimalSearch steaneRows steaneRows steaneBasis 2 3 ⟨singleton q, 0⟩).1 =
      GrowthSearchCertificate.minimalExcludes (fun i => vector (steaneRows i))
        (fun i => vector (steaneRows i)) (reducerVectors steaneBasis)
        2 3 ⟨{q}, ∅⟩ := by
  simpa [PackedNode.toNode, decode_singleton] using
    minimalSearch_refines steaneRows steaneRows steaneBasis 2 3 ⟨singleton q, 0⟩

#eval steaneResult 2 3
#eval steaneResult 3 4
end GrowthSearchPacked.Tests
#print axioms GrowthSearchPacked.Tests.steane_refinement
