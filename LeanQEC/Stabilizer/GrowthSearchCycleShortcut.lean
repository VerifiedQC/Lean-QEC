import LeanQEC.Stabilizer.GrowthSearchTannerCycle

/-! Small, kernel-checkable witnesses for shortcuts of incidence cycles.
This module only interprets witness data; the producer is untrusted. -/
namespace GrowthSearchIncidence

structure CycleData where
  bits : Array Nat
  checks : Array Nat
  deriving Inhabited

def CycleData.Valid (d : CycleData) (n r : Nat) (I : Fin n → Fin r → Prop) : Prop :=
  2 ≤ d.bits.size ∧ d.checks.size = d.bits.size ∧
  (∀ j : Fin d.bits.size, d.bits[j] < n ∧ d.checks[j.val]! < r) ∧
  (∀ i j : Fin d.bits.size, d.bits[i] = d.bits[j] → i = j) ∧
  (∀ i j : Fin d.bits.size, d.checks[i.val]! = d.checks[j.val]! → i = j) ∧
  (∀ j : Fin d.bits.size, ∀ hb : d.bits[j] < n, ∀ hc : d.checks[j.val]! < r,
    I ⟨d.bits[j], hb⟩ ⟨d.checks[j.val]!, hc⟩) ∧
  (∀ j : Fin d.bits.size, ∀ hb : d.bits[(j.val+1)%d.bits.size]! < n,
      ∀ hc : d.checks[j.val]! < r,
    I ⟨d.bits[(j.val+1)%d.bits.size]!, hb⟩ ⟨d.checks[j.val]!, hc⟩)

instance (d : CycleData) (n r : Nat) (I : Fin n → Fin r → Prop) [DecidableRel I] :
    Decidable (d.Valid n r I) := by unfold CycleData.Valid; infer_instance

noncomputable def CycleData.toCycle (d : CycleData) {n r : Nat}
    (I : Fin n → Fin r → Prop) (h : d.Valid n r I) :
    IndexedTannerCycle I d.bits.size where
  two_le := h.1
  bits j := ⟨d.bits[j], (h.2.2.1 j).1⟩
  checks j := ⟨d.checks[j.val]!, (h.2.2.1 j).2⟩
  bits_injective := fun _ _ he => h.2.2.2.1 _ _ (congrArg Fin.val he)
  checks_injective := fun _ _ he => h.2.2.2.2.1 _ _ (congrArg Fin.val he)
  touches_left j := h.2.2.2.2.2.1 j _ _
  touches_right j := by
    have hb := (h.2.2.1 (nextIndex (by have := h.1; omega) j)).1
    simpa [nextIndex, getElem!_pos, Nat.mod_lt _ (show 0 < d.bits.size by have := h.1; omega)] using h.2.2.2.2.2.2 j (by simpa [nextIndex, getElem!_pos, Nat.mod_lt _ (show 0 < d.bits.size by have := h.1; omega)] using hb) (h.2.2.1 j).2

end GrowthSearchIncidence
