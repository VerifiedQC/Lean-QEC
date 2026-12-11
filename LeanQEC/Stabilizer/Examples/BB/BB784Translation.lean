import LeanQEC.Stabilizer.Examples.BB.BB784Symmetry
import LeanQEC.Stabilizer.SectorEquivalence

/-! Translation generators in the existing BB784 coordinates. Only two finite
matrix identities are evaluated (one per axis, jointly for X and Z). All powers
and their logical preservation properties follow algebraically. -/
namespace BB784Translation
open SectorPermutation

def rowStep (axis : Bool) : Fin 392 ≃ Fin 392 :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr
      (Equiv.addRight (if axis then (1 : Fin 28) else 0))
      (Equiv.addRight (if axis then (0 : Fin 14) else 1))).trans finProdFinEquiv)

def columnStep (axis : Bool) : Fin 784 ≃ Fin 784 :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (rowStep axis) (rowStep axis)).trans finSumFinEquiv)

theorem x_rows : ∀ i q,
    BB784_X (rowStep true i) (columnStep true q) = BB784_X i q ∧
    BB784_Z (rowStep true i) (columnStep true q) = BB784_Z i q := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 100000 in
      native_decide

theorem y_rows : ∀ i q,
    BB784_X (rowStep false i) (columnStep false q) = BB784_X i q ∧
    BB784_Z (rowStep false i) (columnStep false q) = BB784_Z i q := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 100000 in
      native_decide

theorem rows (axis : Bool) : ∀ i q,
    BB784_X (rowStep axis i) (columnStep axis q) = BB784_X i q ∧
    BB784_Z (rowStep axis i) (columnStep axis q) = BB784_Z i q := by
  cases axis
  · exact y_rows
  · exact x_rows

def step (axis : Bool) (x : Fin 784 → ZMod 2) := permute (columnStep axis) x

theorem step_kernel (axis : Bool) (x : Fin 784 → ZMod 2)
    (hx : x ∈ LinearMap.ker BB784_Z.toLin') :
    step axis x ∈ LinearMap.ker BB784_Z.toLin' := by
  exact kernel_transport_equiv BB784_Z BB784_Z (columnStep axis) (rowStep axis)
    (inverse_rows _ _ _ (fun i q => (rows axis i q).2)) x hx

theorem step_stabilizer_reflect (axis : Bool) (x : Fin 784 → ZMod 2)
    (hx : step axis x ∈ BB784_X.rowSpace) : x ∈ BB784_X.rowSpace := by
  have ht := rowspace_transport BB784_X BB784_X (columnStep axis).symm (rowStep axis)
    (inverse_rows _ _ _ (fun i q => (rows axis i q).1)) (step axis x) hx
  have he : permute (columnStep axis).symm (step axis x) = x := by
    ext q
    simp [step, permute]
  exact he ▸ ht

theorem step_weight (axis : Bool) (x : Fin 784 → ZMod 2) :
    hammingNorm (step axis x) = hammingNorm x :=
  weight_preserved_equiv (columnStep axis) x

/-- Iterating the two generators supplies the 28 × 14 translations. No
independent native fact is required for any of these 392 choices. -/
def move (g : Fin 28 × Fin 14) (x : Fin 784 → ZMod 2) :=
  (step true)^[g.1.val] ((step false)^[g.2.val] x)

private theorem iterate_kernel (axis : Bool) (k : Nat) (x : Fin 784 → ZMod 2)
    (hx : x ∈ LinearMap.ker BB784_Z.toLin') :
    (step axis)^[k] x ∈ LinearMap.ker BB784_Z.toLin' := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step_kernel axis _ ih

private theorem iterate_reflect (axis : Bool) (k : Nat) (x : Fin 784 → ZMod 2)
    (hx : (step axis)^[k] x ∈ BB784_X.rowSpace) : x ∈ BB784_X.rowSpace := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hx
    exact ih (step_stabilizer_reflect axis _ hx)

private theorem iterate_weight (axis : Bool) (k : Nat) (x : Fin 784 → ZMod 2) :
    hammingNorm ((step axis)^[k] x) = hammingNorm x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', step_weight, ih]

theorem move_kernel (g : Fin 28 × Fin 14) (x : Fin 784 → ZMod 2)
    (hx : x ∈ LinearMap.ker BB784_Z.toLin') :
    move g x ∈ LinearMap.ker BB784_Z.toLin' :=
  iterate_kernel true _ _ (iterate_kernel false _ _ hx)

theorem move_stabilizer_reflect (g : Fin 28 × Fin 14) (x : Fin 784 → ZMod 2)
    (hx : move g x ∈ BB784_X.rowSpace) : x ∈ BB784_X.rowSpace :=
  iterate_reflect false _ _ (iterate_reflect true _ _ hx)

theorem move_weight (g : Fin 28 × Fin 14) (x : Fin 784 → ZMod 2) :
    hammingNorm (move g x) = hammingNorm x := by
  simp only [move, iterate_weight]

end BB784Translation
#print axioms BB784Translation.move_kernel
#print axioms BB784Translation.move_stabilizer_reflect
#print axioms BB784Translation.move_weight
