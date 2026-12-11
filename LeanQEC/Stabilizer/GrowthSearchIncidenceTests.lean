import LeanQEC.Stabilizer.GrowthSearchSupportGraph
namespace GrowthSearchIncidence.Tests
open GrowthSearchBounds

example : Nonempty (Pairing (Fin 0)) := exists_pairing _ (by decide)
example : Nonempty (Pairing (Fin 6)) := exists_pairing _ (by decide)
example : ¬ Nonempty (Pairing (Fin 1)) := by
  rintro ⟨p⟩
  exact p.no_fixed 0 (Subsingleton.elim _ _)

def triangle : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  ![![1,1,0], ![0,1,1], ![1,0,1]]

theorem triangle_kernel : (fun _ : Fin 3 => (1 : ZMod 2)) ∈ LinearMap.ker triangle.toLin' := by
  apply (mem_ker_iff_dotProd_rows_eq_zero triangle _).mpr
  decide

example (i : Fin 3) : Nonempty
    (Pairing ↥(support (triangle i) ∩ support (fun _ : Fin 3 => (1 : ZMod 2)))) :=
  kernel_row_pairing triangle _ triangle_kernel i

def triangleCycle : IncidenceCycle triangle Finset.univ 3 where
  at_least_three := by decide
  bits := id
  checks := id
  bits_injective := Function.injective_id
  checks_injective := Function.injective_id
  in_target := by simp
  touches_left := by decide
  touches_right := by decide

example : LinearIncidence (fun q i => triangle i q ≠ 0) := by
  unfold LinearIncidence
  decide

/-- Three shared checks on two vertices would collapse three pairings onto one
neighbor; the linear-incidence premise correctly rejects this case. -/
example : ¬ LinearIncidence (fun (_ : Fin 2) (_ : Fin 3) => True) := by
  unfold LinearIncidence
  decide

/-- One shared check repeated around three bits is not an incidence cycle. -/
example : ¬ Function.Injective (fun (_ : Fin 3) => (0 : Fin 3)) := by decide

example (v : ↥(support (fun _ : Fin 3 => (1 : ZMod 2))))
    [Fintype ((supportGraph triangle _ triangle_kernel).neighborSet v)] :
    (supportGraph triangle _ triangle_kernel).degree v = 2 := by
  rw [supportGraph_degree triangle (by unfold LinearIncidence; decide)]
  fin_cases v <;> decide
end GrowthSearchIncidence.Tests
