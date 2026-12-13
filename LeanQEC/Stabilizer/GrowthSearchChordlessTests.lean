import LeanQEC.Stabilizer.GrowthSearchChordless

namespace GrowthSearchChordlessTests
open GrowthSearchIncidence
set_option maxRecDepth 100000

def usedSquare : IndexedTannerCycle (usedPattern 4 0 2) 4 where
  two_le := by decide
  bits := id
  checks := id
  bits_injective := Function.injective_id
  checks_injective := Function.injective_id
  touches_left := by decide
  touches_right := by decide

/-- An extra edge at a used check invalidates minimality. -/
theorem used_not_minimal : ¬ usedSquare.Minimal := by
  intro hm
  have h := usedSquare.used_check_only_neighbors (by decide) (by decide) hm 0 2
    (by decide)
  exact (by decide : ¬ ((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1)) h

def outsideSquare : IndexedTannerCycle (outsidePattern 4 0 2) 4 where
  two_le := by decide
  bits := id
  checks j := ⟨j.val, by omega⟩
  bits_injective := Function.injective_id
  checks_injective := by intro a b he; exact Fin.ext (congrArg (fun x : Fin 5 => x.val) he)
  touches_left := by decide
  touches_right := by decide

/-- A fresh check connecting two bits also invalidates minimality. -/
theorem outside_not_minimal : ¬ outsideSquare.Minimal := by
  intro hm
  have h := outsideSquare.outside_check_at_most_one (by decide) (by decide) hm 4
    (by decide) 0 2 (by decide) (by decide)
  contradiction

/-- Repeated bits in an otherwise size-correct certificate are rejected. -/
example : ¬ (CycleData.mk #[0, 0] #[0, 1]).Valid 4 4 (usedPattern 4 0 2) := by decide

/-- The triangle shortcut may have length two; linear incidence must exclude it. -/
example : (usedWitness 3 0 2).bits.size = 2 := by decide

end GrowthSearchChordlessTests
#print axioms GrowthSearchChordlessTests.used_not_minimal
#print axioms GrowthSearchChordlessTests.outside_not_minimal
