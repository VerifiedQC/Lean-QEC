import LeanQEC.Stabilizer.GrowthSearchSparseSplit
open GrowthSearchSparse GrowthSearchMask
namespace SparseDiagnostic
def rows : Array (BitVec 7) := #[85,102,120]
def stabs : Array (BitVec 7) := #[85,102,120]
def columns : Array (BitVec 3) := #[1,2,3,4,5,6,7]
def rowBits : Array (List (Fin 7)) := #[[0,2,4,6],[1,2,5,6],[3,4,5,6]]
def checkIncident : Array (List (Fin 3)) := #[[0],[1],[0,1],[2],[0,2],[1,2],[0,1,2]]
def stabIncident : Array (List (Fin 3)) := #[[0],[1],[0,1],[2],[0,2],[1,2],[0,1,2]]
def weights : Array Nat := #[4,4,4]
def tables : Tables 7 3 3 := ⟨fun i => rows[i.val]!, fun i => stabs[i.val]!,
 fun q => columns[q.val]!, fun i => rowBits[i.val]!, fun q => checkIncident[q.val]!,
 fun q => stabIncident[q.val]!, fun i => weights[i.val]!⟩
def basis : List (Fin 7 × BitVec 7) := [(6,85),(5,51),(4,30)]
def roots : List (Root 7 3) := [⟨1,0,1⟩]

def initial := roots[0]'(by decide)
def searchJob := (3, rootState tables initial.chosen initial.forbidden initial.syndrome)
def frontier := splitJobs tables basis 2 1 searchJob
def owner (i : Fin frontier.length) : Fin 2 :=
  ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
def workerResult (w : Fin 2) : Bool :=
  splitWorker tables basis 2 1 searchJob 2 owner w 100

/-- Conditional assembly only: workers still have to supply their Lean facts. -/
theorem assembled (h : ∀ w, workerResult w = true) :
    (runShared tables basis 2 searchJob.1 searchJob.2).1 = true :=
  splitWorkers_accepts tables basis 2 1 searchJob 2
    owner (fun _ => 100) h
end SparseDiagnostic
open SparseDiagnostic
#print axioms SparseDiagnostic.assembled

def main (args : List String) : IO Unit := do
 if !tables.check then throw (IO.userError "invalid static tables")
 if !rootCheck tables initial.chosen initial.forbidden initial.syndrome then
  throw (IO.userError "invalid root")
 match args with
 | [] =>
   let jobs := frontier
   IO.println s!"PLAN jobs={jobs.length} depth=1 workers=2 cap_per_job=100"
   for w in List.finRange 2 do
     let assigned := (List.finRange jobs.length).filter (fun i => owner i == w)
     IO.println s!"worker={w.val} jobs={assigned.length}"
 | ["scan"] =>
   for (a, i) in frontier.zipIdx do
     match runLimited tables basis 2 a.1 100 a.2 with
     | none => IO.println s!"SUBTASK index={i} status=UNKNOWN node_limit=100"
     | some (accepted, nodes) =>
       IO.println s!"SUBTASK index={i} status=COMPLETE accepted={accepted} nodes={nodes}"
     (← IO.getStdout).flush
 | ["sample", strideText, phaseText, countText] =>
   let some stride := strideText.toNat? | throw (IO.userError "invalid stride")
   let some phase := phaseText.toNat? | throw (IO.userError "invalid phase")
   let some count := countText.toNat? | throw (IO.userError "invalid sample count")
   if stride == 0 || phase >= stride || count == 0 then
     throw (IO.userError "require stride > 0, phase < stride, count > 0")
   let selected := (frontier.zipIdx.filter (fun ai => ai.2 % stride == phase)).take count
   IO.println s!"SAMPLE stride={stride} phase={phase} requested={count} selected={selected.length}"
   (← IO.getStdout).flush
   for (a, i) in selected do
     match runLimited tables basis 2 a.1 100 a.2 with
     | none => IO.println s!"SUBTASK index={i} status=UNKNOWN node_limit=100"
     | some (accepted, nodes) =>
       IO.println s!"SUBTASK index={i} status=COMPLETE accepted={accepted} nodes={nodes}"
     (← IO.getStdout).flush
 | ["worker", value] =>
   let some w := value.toNat? | throw (IO.userError "invalid worker index")
   if h : w < 2 then
     IO.println s!"WORKER index={w} accepted={workerResult ⟨w,h⟩}"
   else throw (IO.userError "worker index out of range")
 | _ => throw (IO.userError "usage: no args for plan; scan; sample STRIDE PHASE COUNT; worker INDEX")
