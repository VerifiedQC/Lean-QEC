import LeanQEC.Stabilizer.GrowthSearchTannerCycle
namespace GrowthSearchIncidence.IndexTests
open SimpleGraph GrowthSearchBounds

def total : Fin 2 → Fin 2 → Prop := fun _ _ => True
instance : DecidableRel (tannerGraph total).Adj := fun a b => by
  cases a <;> cases b <;> dsimp [tannerGraph, total] <;> infer_instance

def square : (tannerGraph total).Walk (.inl 0) (.inl 0) :=
  .cons (v := .inr 0) (by decide) (.cons (v := .inl 1) (by decide)
    (.cons (v := .inr 1) (by decide) (.cons (v := .inl 0) (by decide) .nil)))

theorem square_cycle : square.IsCycle := by
  simp [square, Walk.isCycle_def, Walk.isTrail_def, Walk.support_cons]

/-- Four-edge bipartite cycles really exist without the linearity premise. -/
example : Nonempty (IndexedTannerCycle total 2) := by
  obtain ⟨k, hk, h⟩ := index_cycle total square square_cycle
  have hlen : square.length = 4 := rfl
  have he : k = 2 := by omega
  exact he ▸ h

example : ¬ LinearIncidence total := by unfold LinearIncidence total; decide
example (p : (tannerGraph total).Walk (.inl 0) (.inl 0)) : p.length ≠ 3 := by
  have h := closed_length_even total p
  rw [Nat.even_iff] at h
  omega

example : nextIndex (by decide : 0 < 3) (2 : Fin 3) = 0 := by decide

def triangle : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  ![![1,1,0], ![0,1,1], ![1,0,1]]

def indexedTriangle : IndexedTannerCycle
    (fun (v : ↥(Finset.univ : Finset (Fin 3))) i => triangle i v.val ≠ 0) 3 where
  two_le := by decide
  bits j := ⟨j, Finset.mem_univ _⟩
  checks := id
  bits_injective := by intro a b h; exact congrArg Subtype.val h
  checks_injective := Function.injective_id
  touches_left := by decide
  touches_right := by decide

noncomputable def triangleIncidence : IncidenceCycle triangle Finset.univ 3 :=
  indexedTriangle.toIncidenceCycle triangle Finset.univ (by unfold LinearIncidence; decide)

example : triangleIncidence.bits 2 = 2 := rfl
example (H : Matrix (Fin 3) (Fin 3) (ZMod 2)) (s : Finset (Fin 3)) :
    ¬ Nonempty (IncidenceCycle H s 2) := by
  rintro ⟨c⟩
  have := c.at_least_three
  omega
end GrowthSearchIncidence.IndexTests
