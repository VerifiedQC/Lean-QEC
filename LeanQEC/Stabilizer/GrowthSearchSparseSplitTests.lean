import LeanQEC.Stabilizer.GrowthSearchSparseSplit
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace GrowthSearchSparse.SplitTests
open GrowthSearchMask
def rows : Fin 3 → BitVec 7 := ![85, 102, 120]
def basis : List (Fin 7 × BitVec 7) := [(0, 85), (1, 102), (3, 120)]
def tables : Tables 7 3 3 where
  rows := rows
  stabs := rows
  columns := fun q => BitVec.ofNat 3 (q.val + 1)
  rowBits := fun i => (List.finRange 7).filter (fun q => (rows i).getLsbD q.val)
  checkIncident := fun q => (List.finRange 3).filter (fun i => (rows i).getLsbD q.val)
  stabIncident := fun q => (List.finRange 3).filter (fun i => (rows i).getLsbD q.val)
  weights := fun i => count (rows i)

def roots : List (Root 7 3) :=
  (List.finRange 7).map (fun q => ⟨singleton q, 0, tables.columns q⟩)


/-- Exercise differing split depths, fuel exhaustion and both logical budgets. -/
example : (List.range 5).all (fun depth => (List.range 4).all (fun fuel =>
    [2, 3].all (fun budget => roots.all (fun a =>
      let s := rootState tables a.chosen a.forbidden a.syndrome
      decide ((splitJobs tables basis budget depth (fuel, s)).all
        (fun j => (runShared tables basis budget j.1 j.2).1) =
        (runShared tables basis budget fuel s).1))))) = true := by decide

/-- A real branch expands to multiple jobs and retains the child's fuel. -/
example : let s := rootState tables 1 0 1
    let jobs := splitJobs tables basis 3 1 (3, s)
    1 < jobs.length ∧ jobs.all (fun j => decide (j.1 = 2)) = true := by decide

/-- A nontrivial kernel vector is a rejecting halt, never an empty frontier. -/
example : let s := rootState tables 7 0 0
    let jobs := splitJobs tables basis 3 4 (3, s)
    jobs.length = 1 ∧ jobs.all (fun j =>
      (runShared tables basis 3 j.1 j.2).1) = false := by decide

/-- A worker timeout does not become an accepting result. -/
example : let s := rootState tables 1 0 1
    (splitJobs tables basis 2 1 (3, s)).all (fun j =>
      match runLimited tables basis 2 j.1 0 j.2 with
      | some (true, _) => true
      | _ => false) = false := by decide

/-- Reassemble a real frontier by its Lean indices, with a two-worker assignment. -/
def sampleJob : SearchJob 7 3 3 := (3, rootState tables 1 0 1)
def sampleJobs := splitJobs tables basis 2 1 sampleJob

example : (runShared tables basis 2 sampleJob.1 sampleJob.2).1 = true := by
  apply splitJobs_accepts_of_workers tables basis 2 1 sampleJob 2
    (fun i => ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
  have hw : ∀ i : Fin sampleJobs.length,
      runLimited tables basis 2 sampleJobs[i].1 100 sampleJobs[i].2 =
        some (true, (runShared tables basis 2 sampleJobs[i].1 sampleJobs[i].2).2) := by
    decide
  intro w i _
  exact ⟨100, _, hw i⟩

def sampleOwner (i : Fin sampleJobs.length) : Fin 2 :=
  ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

/-- Executable worker Booleans feed the final acceptance theorem. -/
example : (runShared tables basis 2 sampleJob.1 sampleJob.2).1 = true := by
  apply splitWorkers_accepts tables basis 2 1 sampleJob 2 sampleOwner (fun _ => 100)
  decide

example : splitWorker tables basis 2 1 sampleJob 2 sampleOwner 0 0 = false := by decide

/-- Even a one-job positive frontier is rejected by the Boolean interface. -/
example : splitWorker tables basis 3 4 (3, rootState tables 7 0 0)
    1 (fun _ => 0) 0 100 = false := by decide

end GrowthSearchSparse.SplitTests
