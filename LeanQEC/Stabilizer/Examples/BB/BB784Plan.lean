import LeanQEC.Stabilizer.Examples.BB.BB784Leaf
import LeanQEC.Stabilizer.GrowthSearchSparseSplit
import LeanQEC.Stabilizer.Examples.BB.BB784SparseBasis
import LeanQEC.Stabilizer.Examples.BB.BB784CycleRoots

namespace BB784Proof
open GrowthSearchSparse

def checkFn (rs : List (Root 784 392)) (a : Work) : Bool :=
  match rs[a.pos]? with
  | none => false
  | some r =>
    splitWorker BB784SparseInput.tables BB784SparseBasis.basis 22 a.depth
      (23, rootState BB784SparseInput.tables r.chosen r.forbidden r.syndrome)
      (a.workersMinusOne+1)
      (fun i => ⟨i.val % (a.workersMinusOne+1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
      ⟨a.worker % (a.workersMinusOne+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ a.cap

def checkWork := checkFn BB784CycleRoots.roots

def checkPiece (i : ℕ) : Bool := (pieces[i]?.getD []).all checkWork
end BB784Proof
