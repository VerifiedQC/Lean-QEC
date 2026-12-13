import LeanQEC.Stabilizer.GrowthSearchTannerWalk
namespace GrowthSearchIncidence.TannerTests
open SimpleGraph

def incidence (v : Fin 6) (c : Fin 5) : Prop :=
  v ∈ (![([0,1,3,4] : List (Fin 6)), [1,2], [2,3], [4,5], [5,0]] c)
instance : DecidableRel incidence := fun _ _ => by unfold incidence; infer_instance

def partner (c : Fin 5) (v : Fin 6) : Fin 6 :=
  (![![1,0,2,4,3,5], ![0,2,1,3,4,5], ![0,1,3,2,4,5],
     ![0,1,2,3,5,4], ![5,1,2,3,4,0]] c) v

def pairings (c : Fin 5) : Pairing {v // incidence v c} where
  mate v := ⟨partner c v.val, by
    have h : ∀ c v, incidence v c → incidence (partner c v) c := by decide
    exact h c v.val v.property⟩
  involutive := by
    intro v
    apply Subtype.ext
    exact (show ∀ c v, partner c (partner c v) = v from by decide) c v.val
  no_fixed := by
    intro v hv
    exact (show ∀ c v, incidence v c → partner c v ≠ v from by decide)
      c v.val v.property (congrArg Subtype.val hv)

instance : DecidableRel (pairedGraph incidence pairings).Adj := fun _ _ => by
  dsimp [pairedGraph]
  infer_instance
instance : DecidableRel (tannerGraph incidence).Adj := fun a b => by
  cases a <;> cases b <;> dsimp [tannerGraph] <;> infer_instance

example : LinearIncidence incidence := by unfold LinearIncidence; decide
example : partner 0 0 = 1 ∧ partner 0 3 = 4 := by decide

def hexagon : (pairedGraph incidence pairings).Walk 0 0 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide)
    (.cons (v := 3) (by decide) (.cons (v := 4) (by decide)
      (.cons (v := 5) (by decide) (.cons (v := 0) (by decide) .nil)))))

theorem hexagon_cycle : hexagon.IsCycle := by
  simp [hexagon, Walk.isCycle_def, Walk.isTrail_def, Walk.edges_cons,
    Walk.support_cons]

example : (liftWalk incidence pairings hexagon).length = 12 := by
  rw [liftWalk_length]
  rfl

/-- Check 0 is used on two different paired edges of this cycle. The lifting
result still produces a genuine bipartite cycle with no repeated vertices. -/
example : ∃ c : (tannerGraph incidence).Walk (.inl 0) (.inl 0),
    c.IsCycle ∧ c.length ≤ 12 := by
  exact exists_tanner_cycle incidence pairings hexagon hexagon_cycle

/-- The bipartite graph actually has this shorter cycle through check 0. -/
def shortened : (tannerGraph incidence).Walk (.inl 0) (.inl 0) :=
  .cons (v := .inr 0) (by decide) (.cons (v := .inl 4) (by decide)
    (.cons (v := .inr 3) (by decide) (.cons (v := .inl 5) (by decide)
      (.cons (v := .inr 4) (by decide) (.cons (v := .inl 0) (by decide) .nil)))))

example : shortened.IsCycle ∧ shortened.length = 6 := by
  simp [shortened, Walk.isCycle_def, Walk.isTrail_def, Walk.edges_cons,
    Walk.support_cons]
/-- A closed backtrack is not a trail and cannot be fed to the extraction lemma. -/
def backtrack : (pairedGraph incidence pairings).Walk 0 0 :=
  .cons (v := 1) (by decide) (.cons (v := 0) (by decide) .nil)
example : ¬ backtrack.IsTrail := by simp [backtrack, Walk.isTrail_def]
end GrowthSearchIncidence.TannerTests
