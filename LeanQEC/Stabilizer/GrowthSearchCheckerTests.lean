import LeanQEC.Stabilizer.GrowthSearchCertificate

/-! Kernel-evaluated regression controls for the executable search. These are
small correctness checks, not BB784 results or performance measurements. -/
namespace GrowthSearchChecker.Tests

def triangleChecks : List (Fin 3 → ZMod 2) :=
  [fun q => if q = 0 ∨ q = 1 then 1 else 0,
   fun q => if q = 1 ∨ q = 2 then 1 else 0,
   fun q => if q = 2 ∨ q = 0 then 1 else 0]

def triangleSearch (budget fuel : ℕ) : Bool :=
  (List.finRange 3).all (fun q => boundedExcludes triangleChecks (List.finRange 3)
    budget fuel ⟨{q}, ∅⟩)

/-- All nonempty supports of weight at most two are excluded. -/
theorem triangle_excluded : triangleSearch 2 3 = true := by decide

/-- At weight three, the closed triangle is retained. -/
theorem triangle_positive_control : triangleSearch 3 3 = false := by decide

/-- A prematurely stopped search cannot claim exclusion. -/
theorem triangle_short_budget : triangleSearch 2 1 = false := by decide

/-- Zero fuel is also inconclusive at an unpruned root. -/
theorem triangle_zero_budget : triangleSearch 2 0 = false := by decide

/-- The computed exclusion feeds a quantified mathematical lower bound through
singleton-root coverage; this is not merely an assertion about a Boolean. -/
theorem triangle_closed_support_ge_three (target : Finset (Fin 3))
    (hne : target.Nonempty)
    (hzero : ∀ row ∈ triangleChecks, ∑ q ∈ target, row q = 0) :
    3 ≤ target.card := by
  have h := singleton_roots_sound triangleChecks (List.finRange 3) 2 3
    triangle_excluded target hne hzero (by intro q _; simp)
  omega

/-- Sibling forbidding preserves the second candidate when the first is absent
from the target, and duplicates are harmless to coverage. -/
example : branches (⟨∅, ∅⟩ : Node (Fin 3)) [0, 1, 0] =
    [⟨{0}, ∅⟩, ⟨{1}, {0}⟩, ⟨{0}, {0, 1}⟩] := by
  simp [branches]
  decide

def triangleMatrix : Fin 3 → Fin 3 → ZMod 2 := fun i q =>
  if q = i ∨ q = i + 1 then 1 else 0

theorem pruned_triangle_excluded :
    (List.finRange 3).all (fun q => prunedExcludes triangleMatrix [] 2 2 ⟨{q}, ∅⟩)
      = true := by decide

theorem pruned_triangle_positive_control :
    (List.finRange 3).all (fun q => prunedExcludes triangleMatrix [] 3 3 ⟨{q}, ∅⟩)
      = false := by decide

/-- Each remaining bit can repair only one of the three unsatisfied checks.
The max-cover bound rules out a one-bit completion already at the root. -/
def starMatrix : Fin 3 → Fin 4 → ZMod 2 := fun i q =>
  if q.val = 0 ∨ q.val = i.val + 1 then 1 else 0

theorem maxcover_prunes_star :
    coverPrune starMatrix [] 2 ⟨{0}, ∅⟩ = true := by decide

theorem overlap_rejects_second_half :
    overlapEligible [{0, 1}] (⟨{0}, ∅⟩ : Node (Fin 3)) 1 = false := by decide

theorem overlap_keeps_other_bit :
    overlapEligible [{0, 1}] (⟨{0}, ∅⟩ : Node (Fin 3)) 2 = true := by decide

/-- End-to-end calibration: the executable certificate gives the same sector
contract consumed by the CSS distance theorem. No native evaluation is used. -/
theorem triangle_sector_lower_bound : DistanceCertificate.SectorLowerBound
    triangleMatrix (0 : Matrix (Fin 0) (Fin 3) (ZMod 2)) 3 := by
  apply GrowthSearchCertificate.singletonCertificate_sound triangleMatrix
    (0 : Matrix (Fin 0) (Fin 3) (ZMod 2)) 3 3
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Fin.elim0 i
  · decide

end GrowthSearchChecker.Tests
#print axioms GrowthSearchChecker.Tests.triangle_closed_support_ge_three

#print axioms GrowthSearchChecker.Tests.triangle_sector_lower_bound
