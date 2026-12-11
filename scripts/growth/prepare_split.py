"""Generate indexed split-worker diagnostics, not a BB distance proof.

The generated Lean definitions compute their own frontier. JSON contributes only
the initial diagnostic root; no externally exported child state is imported.
"""
import argparse
import hashlib
import json
from pathlib import Path

from evaluate_sparse import generate


def generate_split(matrix, distance, cycles, depth, workers, cap):
    if distance < 1 or depth < 0 or workers < 1 or cap < 0:
        raise ValueError('positive distance/workers, nonnegative depth/cap required')
    source, count = generate(matrix, distance, cycles)
    if count != 1:
        raise ValueError('split diagnostic requires exactly one initial root')
    prefix = source.split('end SparseDiagnostic\n', 1)[0]
    prefix = prefix.replace('GrowthSearchSparseShared', 'GrowthSearchSparseSplit', 1)
    return prefix + f'''
def initial := roots[0]'(by decide)
def searchJob := ({distance}, rootState tables initial.chosen initial.forbidden initial.syndrome)
def frontier := splitJobs tables basis {distance - 1} {depth} searchJob
def owner (i : Fin frontier.length) : Fin {workers} :=
  ⟨i.val % {workers}, Nat.mod_lt _ (by decide)⟩
def workerResult (w : Fin {workers}) : Bool :=
  splitWorker tables basis {distance - 1} {depth} searchJob {workers} owner w {cap}

/-- Conditional assembly only: workers still have to supply their Lean facts. -/
theorem assembled (h : ∀ w, workerResult w = true) :
    (runShared tables basis {distance - 1} searchJob.1 searchJob.2).1 = true :=
  splitWorkers_accepts tables basis {distance - 1} {depth} searchJob {workers}
    owner (fun _ => {cap}) h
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
   IO.println s!"PLAN jobs={{jobs.length}} depth={depth} workers={workers} cap_per_job={cap}"
   for w in List.finRange {workers} do
     let assigned := (List.finRange jobs.length).filter (fun i => owner i == w)
     IO.println s!"worker={{w.val}} jobs={{assigned.length}}"
 | ["scan"] =>
   for (a, i) in frontier.zipIdx do
     match runLimited tables basis {distance - 1} a.1 {cap} a.2 with
     | none => IO.println s!"SUBTASK index={{i}} status=UNKNOWN node_limit={cap}"
     | some (accepted, nodes) =>
       IO.println s!"SUBTASK index={{i}} status=COMPLETE accepted={{accepted}} nodes={{nodes}}"
     (← IO.getStdout).flush
 | ["sample", strideText, phaseText, countText] =>
   let some stride := strideText.toNat? | throw (IO.userError "invalid stride")
   let some phase := phaseText.toNat? | throw (IO.userError "invalid phase")
   let some count := countText.toNat? | throw (IO.userError "invalid sample count")
   if stride == 0 || phase >= stride || count == 0 then
     throw (IO.userError "require stride > 0, phase < stride, count > 0")
   let selected := (frontier.zipIdx.filter (fun ai => ai.2 % stride == phase)).take count
   IO.println s!"SAMPLE stride={{stride}} phase={{phase}} requested={{count}} selected={{selected.length}}"
   (← IO.getStdout).flush
   for (a, i) in selected do
     match runLimited tables basis {distance - 1} a.1 {cap} a.2 with
     | none => IO.println s!"SUBTASK index={{i}} status=UNKNOWN node_limit={cap}"
     | some (accepted, nodes) =>
       IO.println s!"SUBTASK index={{i}} status=COMPLETE accepted={{accepted}} nodes={{nodes}}"
     (← IO.getStdout).flush
 | ["worker", value] =>
   let some w := value.toNat? | throw (IO.userError "invalid worker index")
   if h : w < {workers} then
     IO.println s!"WORKER index={{w}} accepted={{workerResult ⟨w,h⟩}}"
   else throw (IO.userError "worker index out of range")
 | _ => throw (IO.userError "usage: no args for plan; scan; sample STRIDE PHASE COUNT; worker INDEX")
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--matrix', type=Path, required=True)
    parser.add_argument('--distance', type=int, required=True)
    parser.add_argument('--cycle-roots', type=Path, required=True)
    parser.add_argument('--depth', type=int, required=True)
    parser.add_argument('--workers', type=int, required=True)
    parser.add_argument('--cap', type=int, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    source = generate_split(args.matrix, args.distance, args.cycle_roots,
                            args.depth, args.workers, args.cap)
    args.output.mkdir(parents=True, exist_ok=False)
    (args.output / 'SplitRun.lean').write_text(source)
    receipt = {
        'method': 'generated diagnostic and conditional assembly; not a distance proof',
        'distance': args.distance, 'depth': args.depth, 'workers': args.workers,
        'cap_per_job': args.cap,
        'source_sha256': hashlib.sha256(source.encode()).hexdigest(),
        'matrix_sha256': hashlib.sha256(args.matrix.read_bytes()).hexdigest(),
        'root_sha256': hashlib.sha256(args.cycle_roots.read_bytes()).hexdigest(),
        'generator_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    (args.output / 'input.json').write_text(json.dumps(receipt, indent=2) + '\n')


if __name__ == '__main__':
    main()
