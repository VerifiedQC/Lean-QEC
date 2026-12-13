import LeanQEC.Stabilizer.Examples.BB.BB784Plan
import LeanQEC.Stabilizer.GrowthSearchSparseFast

namespace BB784Proof
open GrowthSearchSparse

deriving instance DecidableEq for GrowthSearchSparse.Root

private theorem kept_eq : kept = BB784CycleRoots.roots := by
  set_option maxRecDepth 100000 in
    set_option maxHeartbeats 0 in
      native_decide

private theorem soundAt (rs : List (Root 784 392)) (a : Work)
    (h : workAt rs a = true) : checkFn rs a = true := by
  unfold workAt at h
  unfold checkFn
  cases he : rs[a.pos]? with
  | none => rw [he] at h; contradiction
  | some r =>
    rw [he] at h
    exact fastSplitWorker_sound _ _ _ _ _ _ _ _ _ h

theorem of_fast (i : ℕ) (h : fastCheckPiece i = true) : checkPiece i = true := by
  unfold fastCheckPiece at h
  rw [kept_eq] at h
  unfold checkPiece
  unfold checkWork
  apply List.all_eq_true.mpr
  intro a ha
  exact soundAt BB784CycleRoots.roots a (List.all_eq_true.mp h a ha)
end BB784Proof
#print axioms BB784Proof.of_fast
