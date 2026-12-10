"""Bounded Lean execution diagnostics for the verified sparse execution path.

This does not prove root coverage, matrix correspondence, or a code distance.
A supplied cycle-root JSON is untrusted diagnostic input (list of bit-index lists).
"""
import argparse
import hashlib
import gzip
import json
import os
from pathlib import Path
import signal
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]

def generate(matrix, distance, cycles=None, node_limit=None):
    lines = Path(matrix).read_text().splitlines()
    n, r, t = map(int, lines[0].split())
    entries = [list(map(int, line.split())) for line in lines[1:]]
    assert len(entries) == r + t
    assert all(a[0] == len(a[1:]) and len(set(a[1:])) == a[0] and
               all(0 <= q < n for q in a[1:]) for a in entries)
    supports = [a[1:] for a in entries]
    masks = [sum(1 << q for q in a) for a in supports]
    rows, stabs = masks[:r], masks[r:]
    assert all(bin(a & b).count('1') % 2 == 0 for a in rows for b in stabs)
    columns = [sum(1 << i for i, a in enumerate(rows) if (a >> q) & 1) for q in range(n)]
    basis = {}
    for a in stabs:
        while a:
            p = a.bit_length() - 1
            if p in basis:
                a ^= basis[p]
            else:
                basis[p] = a
                break
    if cycles is None:
        roots = [(1 << q, (1 << q) - 1, columns[q]) for q in range(n)]
    else:
        roots = []
        for support in json.loads(Path(cycles).read_text()):
            assert support and len(set(support)) == len(support)
            assert all(isinstance(q, int) and 0 <= q < n for q in support)
            chosen = sum(1 << q for q in support)
            syndrome = 0
            for q in support:
                syndrome ^= columns[q]
            roots.append((chosen, 0, syndrome))
    def array(xs):
        return '#[' + ','.join(map(str, xs)) + ']'
    def lists(xs):
        return array('[' + ','.join(map(str, a)) + ']' for a in xs)
    module = 'GrowthSearchSparseLimit' if node_limit is not None else 'GrowthSearchSparseShared'
    call = f'''let result := runShared tables basis {distance-1} {distance} state'''
    if node_limit is not None:
        call = f'''let bounded := runLimited tables basis {distance-1} {distance} ({node_limit} - nodes) state
  let some result := bounded | do
   IO.println s!"LIMIT_EXHAUSTED root={{completed+1}} node_limit={node_limit} completed_nodes={{nodes}}"
   excluded := false
   capped := true
   break'''
    source = f'''import LeanQEC.Stabilizer.{module}
open GrowthSearchSparse GrowthSearchMask
namespace SparseDiagnostic
def rows : Array (BitVec {n}) := {array(rows)}
def stabs : Array (BitVec {n}) := {array(stabs)}
def columns : Array (BitVec {r}) := {array(columns)}
def rowBits : Array (List (Fin {n})) := {lists(supports[:r])}
def checkIncident : Array (List (Fin {r})) := {lists([[i for i,a in enumerate(rows) if (a>>q)&1] for q in range(n)])}
def stabIncident : Array (List (Fin {t})) := {lists([[i for i,a in enumerate(stabs) if (a>>q)&1] for q in range(n)])}
def weights : Array Nat := {array(bin(a).count('1') for a in stabs)}
def tables : Tables {n} {r} {t} := ⟨fun i => rows[i.val]!, fun i => stabs[i.val]!,
 fun q => columns[q.val]!, fun i => rowBits[i.val]!, fun q => checkIncident[q.val]!,
 fun q => stabIncident[q.val]!, fun i => weights[i.val]!⟩
def basis : List (Fin {n} × BitVec {n}) := [{','.join(f'({p},{a})' for p,a in sorted(basis.items(),reverse=True))}]
def roots : List (Root {n} {r}) := [{','.join(f'⟨{a},{b},{c}⟩' for a,b,c in roots)}]
end SparseDiagnostic
open SparseDiagnostic
def main : IO Unit := do
 let start ← IO.monoMsNow
 if !tables.check then throw (IO.userError "invalid static tables")
 let mut states := #[]
 for a in roots do
  if !rootCheck tables a.chosen a.forbidden a.syndrome then
   throw (IO.userError "invalid root")
  states := states.push (rootState tables a.chosen a.forbidden a.syndrome)
 let prepared ← IO.monoMsNow
 let mut nodes := 0
 let mut completed := 0
 let mut excluded := true
 let mut capped := false
 for state in states do
  {call}
  nodes := nodes + result.2
  completed := completed + 1
  IO.println s!"root={{completed}} excluded={{result.1}} nodes={{result.2}}"
  if !result.1 then
   excluded := false
   break
 let stop ← IO.monoMsNow
 IO.println s!"RESULT excluded={{excluded}} capped={{capped}} roots={{completed}} completed_nodes={{nodes}} setup_ms={{prepared-start}} search_ms={{stop-prepared}} elapsed_ms={{stop-start}}"
'''
    return source, len(roots)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--matrix', type=Path, required=True)
    p.add_argument('--distance', type=int, required=True)
    p.add_argument('--cycle-roots', type=Path)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--lake-dir', type=Path, default=ROOT)
    p.add_argument('--timeout', type=float, default=60)
    p.add_argument('--node-limit', type=int, help='global allowance across all supplied roots; exhaustion is inconclusive')
    p.add_argument('--native', action='store_true', help='compile and execute a native binary')
    p.add_argument('--native-cache', type=Path, help='persistent C/object cache (requires --native)')
    args = p.parse_args()
    if args.distance < 1 or args.timeout <= 0 or (args.node_limit is not None and args.node_limit < 0):
        p.error('distance and timeout must be positive; node limit must be nonnegative')
    from build_native import repository_state
    source_state = repository_state()
    runner_sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    args.output.mkdir(parents=True, exist_ok=False)
    source, root_count = generate(args.matrix, args.distance, args.cycle_roots, args.node_limit)
    src = args.output.resolve() / 'Run.lean'
    src.write_text(source)
    build_manifest = None
    if args.native:
        from build_native import build
        cache = args.native_cache or args.output/'native-cache'
        binary = args.output.resolve()/'Run'
        build_manifest = build(src, args.lake_dir, cache, binary)
        cmd = [str(binary)]
    else:
        cmd = ['lake', 'env', 'lean', '--run', str(src)]
    start = time.monotonic()
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, start_new_session=True, cwd=args.lake_dir.resolve())
    timed_out = False
    try:
        log, _ = proc.communicate(timeout=args.timeout)
    except subprocess.TimeoutExpired:
        timed_out = True
        os.killpg(proc.pid, signal.SIGTERM)
        try:
            log, _ = proc.communicate(timeout=5)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            log, _ = proc.communicate()
    (args.output / 'run.log').write_text(log)
    if build_manifest is not None:
        packed = gzip.compress((json.dumps(build_manifest, indent=2)+'\n').encode(), mtime=0)
        (args.output / 'native-build.json.gz').write_bytes(packed)
        build_manifest = {k:v for k,v in build_manifest.items() if k != 'modules'} | dict(
            module_count=len(build_manifest['modules']), manifest='native-build.json.gz',
            manifest_sha256=hashlib.sha256(packed).hexdigest())
    result = dict(method=('Lean-compiled native executable' if args.native else 'Lean --run bytecode')+'; diagnostic, not a theorem',
                  node_limit=args.node_limit,
                  native_build=build_manifest,
                  status='TIMEOUT_INCONCLUSIVE' if timed_out else
                  ('NODE_LIMIT_INCONCLUSIVE' if 'LIMIT_EXHAUSTED ' in log else
                   ('EXECUTED' if proc.returncode == 0 and 'RESULT ' in log else 'FAILED_INCONCLUSIVE')),
                  root_kind='cycle input, coverage unproved' if args.cycle_roots else 'all cumulative-forbidden singletons',
                  root_count=root_count, distance=args.distance, fuel=args.distance,
                  source_sha256=hashlib.sha256(source.encode()).hexdigest(),
                  runner_sha256=runner_sha,
                  cycle_roots_sha256=hashlib.sha256(args.cycle_roots.read_bytes()).hexdigest() if args.cycle_roots else None,
                  matrix_sha256=hashlib.sha256(args.matrix.read_bytes()).hexdigest(),
                  source_commit=source_state['commit'],
                  repository_start=source_state, repository_end=repository_state(),
                  command=cmd, exit_code=proc.returncode, wall_seconds=time.monotonic()-start)
    (args.output / 'summary.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k != 'native_build'}), flush=True)

if __name__ == '__main__':
    main()
