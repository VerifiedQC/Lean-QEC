import LeanQEC.Stabilizer.Examples.BB.BB784Translation
import LeanQEC.Stabilizer.GrowthSearchBounds

/-! The diagnostic cycle canonicalizer uses both translations and y reflection.
This module verifies the extra reflection and exposes the combined family;
the previously proved translation-only interface remains unchanged. -/
namespace BB784RootSymmetry
open SectorPermutation GrowthSearchBounds

def negateY : Fin 14 ≃ Fin 14 := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
def rowReflect : Fin 392 ≃ Fin 392 :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (Equiv.refl (Fin 28)) negateY).trans finProdFinEquiv)
def columnReflect : Fin 784 ≃ Fin 784 :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr rowReflect rowReflect).trans finSumFinEquiv)

theorem reflected_rows : ∀ i q,
    BB784_X (rowReflect i) (columnReflect q) = BB784_X i q ∧
    BB784_Z (rowReflect i) (columnReflect q) = BB784_Z i q := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 100000 in
      native_decide

def reflect (x : Fin 784 → ZMod 2) := permute columnReflect x

theorem reflect_kernel (x : Fin 784 → ZMod 2)
    (hx : x ∈ LinearMap.ker BB784_Z.toLin') :
    reflect x ∈ LinearMap.ker BB784_Z.toLin' := by
  exact kernel_transport_equiv BB784_Z BB784_Z columnReflect rowReflect
    (inverse_rows _ _ _ (fun i q => (reflected_rows i q).2)) x hx

theorem reflect_stabilizer_reflect (x : Fin 784 → ZMod 2)
    (hx : reflect x ∈ BB784_X.rowSpace) : x ∈ BB784_X.rowSpace := by
  have ht := rowspace_transport BB784_X BB784_X columnReflect.symm rowReflect
    (inverse_rows _ _ _ (fun i q => (reflected_rows i q).1)) (reflect x) hx
  have he : permute columnReflect.symm (reflect x) = x := by
    ext q
    simp [reflect, permute]
  exact he ▸ ht

def move (g : (Fin 28 × Fin 14) × Bool) (x : Fin 784 → ZMod 2) :=
  if g.2 then reflect (BB784Translation.move g.1 x) else BB784Translation.move g.1 x

theorem move_kernel (g : (Fin 28 × Fin 14) × Bool) (x : Fin 784 → ZMod 2)
    (hx : x ∈ LinearMap.ker BB784_Z.toLin') :
    move g x ∈ LinearMap.ker BB784_Z.toLin' := by
  unfold move
  split
  · exact reflect_kernel _ (BB784Translation.move_kernel _ _ hx)
  · exact BB784Translation.move_kernel _ _ hx

theorem move_stabilizer_reflect (g : (Fin 28 × Fin 14) × Bool) (x : Fin 784 → ZMod 2)
    (hx : move g x ∈ BB784_X.rowSpace) : x ∈ BB784_X.rowSpace := by
  unfold move at hx
  split at hx
  · exact BB784Translation.move_stabilizer_reflect _ _ (reflect_stabilizer_reflect _ hx)
  · exact BB784Translation.move_stabilizer_reflect _ _ hx

theorem move_weight (g : (Fin 28 × Fin 14) × Bool) (x : Fin 784 → ZMod 2) :
    hammingNorm (move g x) = hammingNorm x := by
  unfold move
  split
  · rw [show reflect _ = permute columnReflect _ from rfl,
      weight_preserved_equiv, BB784Translation.move_weight]
  · exact BB784Translation.move_weight _ _

/-- Pullback coordinate map: support membership uses this direction, not its inverse. -/
def coordinate (g : (Fin 28 × Fin 14) × Bool) (q : Fin 784) : Fin 784 :=
  (BB784Translation.columnStep false)^[g.1.2.val]
    ((BB784Translation.columnStep true)^[g.1.1.val]
      (if g.2 then columnReflect q else q))

private theorem iterate_step_apply (axis : Bool) (k : Nat)
    (x : Fin 784 → ZMod 2) (q : Fin 784) :
    (BB784Translation.step axis)^[k] x q =
      x ((BB784Translation.columnStep axis)^[k] q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (BB784Translation.step axis)^[k] x (BB784Translation.columnStep axis q) = _
    rw [ih, Function.iterate_succ_apply]

theorem move_apply (g : (Fin 28 × Fin 14) × Bool) (x : Fin 784 → ZMod 2)
    (q : Fin 784) : move g x q = x (coordinate g q) := by
  unfold move coordinate
  split <;> simp [reflect, permute, BB784Translation.move, iterate_step_apply, *]

theorem mem_support_move (g : (Fin 28 × Fin 14) × Bool)
    (x : Fin 784 → ZMod 2) (q : Fin 784) :
    q ∈ support (move g x) ↔ coordinate g q ∈ support x := by
  simp [support, move_apply]

end BB784RootSymmetry
#print axioms BB784RootSymmetry.move_kernel
#print axioms BB784RootSymmetry.move_stabilizer_reflect
#print axioms BB784RootSymmetry.move_weight
#print axioms BB784RootSymmetry.mem_support_move
