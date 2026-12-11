import LeanQEC.Stabilizer.GrowthSearchSparse

namespace GrowthSearchSparse.Tests

def stabs : Fin 1 → BitVec 3 := fun _ => 0b011
def weights : Fin 1 → ℕ := fun _ => 2
def incident (q : Fin 3) : List (Fin 1) := if q.val < 2 then [0] else []
def parent : State 3 1 := ⟨0b001, 0, 1, fun _ => 1⟩

lemma parent_valid : Valid stabs parent := by
  unfold Valid
  decide
example : eligible weights incident parent 1 = false := by decide
example : eligible weights incident parent 2 = true := by decide

/-- An eligible extension preserves the cached-count/overlap invariant. -/
example : Valid stabs (add stabs 2 parent) :=
  add_valid stabs 2 parent parent_valid (by decide)

/-- Without the parent invariant an unrelated bit would bypass an already
violated bound. This is why the sparse equivalence theorem requires Valid. -/
def invalidParent : State 3 1 := ⟨0b011, 0, 2, fun _ => 2⟩
example : eligible weights incident invalidParent 2 = true := by decide
example : GrowthSearchMask.eligible [0b011] invalidParent.toPacked 2 = false := by decide

def checks : Fin 1 → BitVec 3 := fun _ => 0b101
def columns : Fin 3 → BitVec 1 := ![1, 0, 1]
def runtimeParent : RuntimeState 3 1 1 := ⟨parent, 1⟩

lemma runtime_parent_valid : RuntimeValid checks stabs runtimeParent := by
  refine ⟨parent_valid, ?_⟩
  intro i
  fin_cases i
  decide

example : RuntimeValid checks stabs (addRuntime stabs columns 2 runtimeParent) := by
  apply addRuntime_valid checks stabs columns ?_ weights incident ?_ ?_
    runtimeParent runtime_parent_valid 2 (by decide)
  · intro q i
    fin_cases q <;> fin_cases i <;> decide
  · intro i
    fin_cases i
    decide
  · intro q i
    fin_cases q <;> fin_cases i <;> decide

example : (addRuntime stabs columns 2 runtimeParent).syndrome = 0 := by decide

/-- A wrong column table really does break the cache invariant; its static
correctness premise cannot be dropped. -/
example : ¬ RuntimeValid checks stabs (addRuntime stabs (fun _ => 0) 2 runtimeParent) := by
  unfold RuntimeValid Valid
  decide

def rowBits : Fin 1 → List (Fin 3) := fun _ => [0, 2]
def checkIncident (q : Fin 3) : List (Fin 1) := if q = 0 ∨ q = 2 then [0] else []

example : coverageCached checkIncident runtimeParent 2 = 1 := by decide
example : coverageCached checkIncident runtimeParent 1 = 0 := by decide
example : maxCoverCached rowBits checkIncident weights incident runtimeParent = 1 := by decide

/-- Duplicate sparse candidates do not overcount the maximum. -/
example : maxCoverCached (fun _ => [0, 2, 2]) checkIncident weights incident runtimeParent = 1 := by decide

example : maxCoverCached rowBits checkIncident weights incident
    (addRuntime stabs columns 2 runtimeParent) = 0 := by decide

end GrowthSearchSparse.Tests
