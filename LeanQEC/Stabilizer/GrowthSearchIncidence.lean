import LeanQEC.Stabilizer.GrowthSearchBounds
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Incidence prerequisites for short-cycle coverage. These results do not yet
prove a Moore bound or completeness of the diagnostic cycle enumeration. -/
namespace GrowthSearchIncidence
open GrowthSearchBounds

structure Pairing (α : Type*) where
  mate : α → α
  involutive : Function.Involutive mate
  no_fixed : ∀ a, mate a ≠ a

/-- Every finite even set admits a fixed-point-free involution, including the
empty set. This is a mathematical pairing, not a trusted executable choice. -/
theorem exists_pairing (α : Type*) [Fintype α] (h : Even (Fintype.card α)) :
    Nonempty (Pairing α) := by
  classical
  obtain ⟨k, hk⟩ := h
  have hc : Fintype.card α = Fintype.card (Fin k × Fin 2) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  let e := Fintype.equivOfCardEq hc
  let swap : Fin k × Fin 2 → Fin k × Fin 2 := fun p => (p.1, p.2 + 1)
  have hs : Function.Involutive swap := by
    intro p
    have hh : ∀ j : Fin 2, j + 1 + 1 = j := by decide
    exact Prod.ext rfl (hh p.2)
  have hn : ∀ p, swap p ≠ p := by
    intro p hp
    have hh : ∀ j : Fin 2, j + 1 ≠ j := by decide
    exact hh p.2 (congrArg Prod.snd hp)
  refine ⟨⟨fun a => e.symm (swap (e a)), ?_, ?_⟩⟩
  · intro a
    simp only [Equiv.apply_symm_apply, hs (e a), Equiv.symm_apply_apply]
  · intro a ha
    apply hn (e a)
    simpa using congrArg e ha

/-- A zero syndrome has an even number of support incidences at each check. -/
theorem kernel_row_even {n r : Nat} (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) (hx : x ∈ LinearMap.ker H.toLin') (i : Fin r) :
    Even (support (H i) ∩ support x).card := by
  have hz := (mem_ker_iff_dotProd_rows_eq_zero H x).mp hx i
  have he : H i ⬝ᵥ x = ((support (H i) ∩ support x).card : ZMod 2) := by
    change (∑ q, H i q * x q) = _
    calc
      _ = ∑ q : Fin n, if H i q ≠ 0 ∧ x q ≠ 0 then (1 : ZMod 2) else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        have hh : ∀ a b : ZMod 2, a * b = if a ≠ 0 ∧ b ≠ 0 then 1 else 0 := by decide
        exact hh _ _
      _ = _ := by
        rw [Finset.sum_boole]
        congr 2
        ext q
        simp [support]
  rw [he] at hz
  exact ZMod.natCast_eq_zero_iff_even.mp hz

theorem kernel_row_pairing {n r : Nat} (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) (hx : x ∈ LinearMap.ker H.toLin') (i : Fin r) :
    Nonempty (Pairing ↥(support (H i) ∩ support x)) := by
  apply exists_pairing
  rw [Fintype.card_coe]
  exact kernel_row_even H x hx i

/-- The cycle needed by the root enumerator has distinct bit vertices AND
check vertices. An ordinary cycle in a paired graph is not this certificate. -/
structure IncidenceCycle {n r : Nat} (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (target : Finset (Fin n)) (k : Nat) where
  at_least_three : 3 ≤ k
  bits : Fin k → Fin n
  checks : Fin k → Fin r
  bits_injective : Function.Injective bits
  checks_injective : Function.Injective checks
  in_target : ∀ j, bits j ∈ target
  touches_left : ∀ j, H (checks j) (bits j) ≠ 0
  touches_right : ∀ j, H (checks j) (bits ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩) ≠ 0

end GrowthSearchIncidence
#print axioms GrowthSearchIncidence.exists_pairing
#print axioms GrowthSearchIncidence.kernel_row_even
#print axioms GrowthSearchIncidence.kernel_row_pairing
