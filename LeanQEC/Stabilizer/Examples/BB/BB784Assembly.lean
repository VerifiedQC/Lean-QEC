import LeanQEC.Stabilizer.Examples.BB.BB784Plan
import LeanQEC.Stabilizer.GrowthSearchSparseAssembly

/-! Reassemble all 285 independently checked facts. The flattened list of
tasks must agree *definitionally* with the workers for every filtered root.
The certificate does not read indices, results or counters from a log. -/
namespace BB784Proof
open GrowthSearchSparse BB784SparseInput BB784SparseBasis BB784CycleRoots
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-- Number of workers minus one. The first two roots use 64 and 44 workers.
Each remaining root uses one worker with no preliminary splitting. -/
private def workerPred (i : ℕ) : ℕ :=
  if i = 0 then 63 else if i = 1 then 43 else 0

private def levels (i : ℕ) : ℕ := if i < 2 then 6 else 0
private def allowance (i : ℕ) : ℕ := if i < 2 then 10000000 else 50000000

private def needed (i : ℕ) : List Work :=
  (List.range (workerPred i + 1)).map fun w =>
    ⟨i, levels i, workerPred i, w, allowance i⟩

private theorem plan_length : pieces.length = 285 := by rfl

private theorem plan_exact : pieces.flatten = (List.range 730).flatMap needed := by
  rfl

private theorem work_checked (h : ∀ i : Fin 285, checkPiece i.val = true)
    (a : Work) (ha : a ∈ pieces.flatten) : checkWork a = true := by
  obtain ⟨batch, hb, hab⟩ := List.mem_flatten.mp ha
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hb
  have hi' : i < 285 := plan_length ▸ hi
  have hp : checkPiece i = true := h ⟨i, hi'⟩
  unfold checkPiece at hp
  rw [List.getElem?_eq_getElem hi, he] at hp
  exact List.all_eq_true.mp (show batch.all checkWork = true from hp) a hab

private theorem checkFn_sound (rs : List (Root 784 392)) (i : ℕ) (r : Root 784 392)
    (heg : rs[i]? = some r) (w : Fin (workerPred i + 1))
    (hw : checkFn rs ⟨i, levels i, workerPred i, w.val, allowance i⟩ = true) :
    splitWorker tables basis 22 (levels i) (23, rootState tables r.chosen r.forbidden r.syndrome)
      (workerPred i + 1) (fun j => ⟨j.val % (workerPred i + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
      w (allowance i) = true := by
  have hmod : (⟨w.val % (workerPred i + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ :
      Fin (workerPred i + 1)) = w := Fin.ext (Nat.mod_eq_of_lt w.isLt)
  delta checkFn at hw
  rewrite [heg] at hw
  rewrite [← hmod]
  exact hw

private theorem root_checked (h : ∀ i : Fin 285, checkPiece i.val = true)
    (r : Root 784 392) (hr : r ∈ roots) :
    sharedRoots tables basis 23 23 [r] = true := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hr
  have hi' : i < 730 := Nat.lt_of_lt_of_eq hi BB784CycleRoots.checked_data.2.1
  apply sharedRoots_singleton_of_splitWorkers tables basis 23 23 (levels i) r
    tables_checked (roots_valid r hr) (workerPred i + 1)
    (fun j => ⟨j.val % (workerPred i + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    (fun _ => allowance i)
  intro w
  have hw : checkWork ⟨i, levels i, workerPred i, w.val, allowance i⟩ = true := by
    apply work_checked h
    rw [plan_exact]
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi',
      List.mem_map.mpr ⟨w.val, List.mem_range.mpr w.isLt, rfl⟩⟩
  have heg : roots[i]? = some r := (List.getElem?_eq_getElem hi).trans (congrArg some he)
  unfold checkWork at hw
  exact checkFn_sound roots i r heg w hw

/-- All pieces certify exclusion at the same fuel and distance. -/
theorem assemble (h : ∀ i : Fin 285, checkPiece i.val = true) :
    sharedRoots tables basis 23 23 roots = true := by
  unfold sharedRoots
  refine Bool.and_eq_true_iff.mpr ⟨tables_checked, List.all_eq_true.mpr ?_⟩
  intro r hr
  have ha := root_checked h r hr
  simpa only [sharedRoots, tables_checked, Bool.true_and, List.all_cons,
    List.all_nil, Bool.and_true] using ha

end BB784Proof
#print axioms BB784Proof.assemble
