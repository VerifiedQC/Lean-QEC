import LeanQEC.Stabilizer.Examples.BB.BB784RootSymmetry

/-! Translation equivalences and a kernel-checked choice sending a block's
basepoint to any desired bit. No matrix identity is re-evaluated. -/
namespace BB784Basepoint
open BB784Translation

def columns (g : Fin 28 × Fin 14) : Fin 784 ≃ Fin 784 :=
  ((columnStep true)^g.1.val).trans ((columnStep false)^g.2.val)
def rows (g : Fin 28 × Fin 14) : Fin 392 ≃ Fin 392 :=
  ((rowStep true)^g.1.val).trans ((rowStep false)^g.2.val)

theorem columns_eq_coordinate (g : Fin 28 × Fin 14) (q : Fin 784) :
    columns g q = BB784RootSymmetry.coordinate (g, false) q := by
  simp [columns, BB784RootSymmetry.coordinate, Equiv.Perm.coe_pow]

private theorem iterate_rows (axis : Bool) (k : Nat) (r : Fin 392) (q : Fin 784) :
    BB784_Z ((rowStep axis)^[k] r) ((columnStep axis)^[k] q) = BB784_Z r q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [(BB784Translation.rows axis _ _).2, ih]

theorem matrix (g : Fin 28 × Fin 14) (r : Fin 392) (q : Fin 784) :
    BB784_Z (rows g r) (columns g q) = BB784_Z r q := by
  simp only [rows, columns, Equiv.trans_apply, Equiv.Perm.coe_pow]
  rw [iterate_rows, iterate_rows]

theorem matrix_inverse (g : Fin 28 × Fin 14) (r : Fin 392) (q : Fin 784) :
    BB784_Z ((rows g).symm r) ((columns g).symm q) = BB784_Z r q := by
  simpa using (matrix g ((rows g).symm r) ((columns g).symm q)).symm

def shift (q : Fin 784) : Fin 28 × Fin 14 :=
  (⟨q.val % 392 / 14, by omega⟩, ⟨q.val % 14, Nat.mod_lt _ (by decide)⟩)
def base (q : Fin 784) : Fin 784 := if q.val < 392 then 0 else 392

theorem base_cases (q : Fin 784) : base q = 0 ∨ base q = 392 := by
  unfold base; split <;> simp

/-- Only 784 explicit coordinate equalities, checked by the kernel. -/
theorem shift_base : ∀ q : Fin 784, columns (shift q) (base q) = q := by
  set_option maxRecDepth 100000 in
    set_option maxHeartbeats 0 in
      decide

end BB784Basepoint
#print axioms BB784Basepoint.matrix
#print axioms BB784Basepoint.shift_base
