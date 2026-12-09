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

end GrowthSearchSparse.Tests
