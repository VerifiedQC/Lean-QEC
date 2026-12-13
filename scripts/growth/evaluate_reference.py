"""Bounded feasibility checks for the proved Finset reference evaluator.

This is proof-evaluation diagnostics, not a C++/Lean throughput comparison.
Cases use complete singleton roots, first-unsatisfied-row branching, size/maxcover
and overlap pruning, and no reducer basis. They do NOT use the C++ cycle roots.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--output', type=Path, required=True)
p.add_argument('--lake-dir', type=Path, default=ROOT,
               help='Pinned Lake environment with the reference modules built')
p.add_argument('--case', action='append', required=True,
               help='n:d:kernel or n:d:native, e.g. 72:3:kernel (exclude weights < d)')
p.add_argument('--timeout', type=float, default=60)
a = p.parse_args()
if a.timeout <= 0:
    p.error('--timeout must be positive')
cases = []
for text in a.case:
    fields = text.split(':')
    if len(fields) != 3:
        p.error('case must be n:d:kernel or n:d:native')
    n, d, method = int(fields[0]), int(fields[1]), fields[2]
    if n not in (72, 144) or d < 1 or method not in ('kernel', 'native'):
        p.error('supported n are 72/144, d must be positive, method kernel/native')
    cases.append((n, d, method))
out = a.output.resolve()
out.mkdir(parents=True, exist_ok=False)
lake_dir = a.lake_dir.resolve()
version = subprocess.check_output(['lake', '--dir', str(lake_dir), 'env', 'lean', '--version'], text=True).strip()
head = subprocess.check_output(['git', '-C', str(ROOT), 'rev-parse', 'HEAD'], text=True).strip()
source_paths = ['GrowthSearchBounds.lean', 'GrowthSearchChecker.lean',
                'GrowthSearchCertificate.lean', 'GrowthSearchTriviality.lean']
source_hashes = {name: hashlib.sha256((ROOT / 'LeanQEC/Stabilizer' / name).read_bytes()).hexdigest()
                 for name in source_paths}
compiled_hashes = {name: hashlib.sha256((lake_dir / ".lake/build/lib/lean/LeanQEC/Stabilizer" / name.replace(".lean", ".olean")).read_bytes()).hexdigest()
                   for name in source_paths}
runner_hash = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
results = []
for n, d, method in cases:
    l = 6 if n == 72 else 12
    name = f'bb{n}-bound{d}-{method}'
    source = out / f'{name}.lean'
    source.write_text(f'''import LeanQEC.Stabilizer.BB
import LeanQEC.Stabilizer.GrowthSearchCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ReferenceFeasibility
-- Fixed roots and rules: singletonCertificate, budget d-1, fuel d.
def A := BB3_matrix {l} 6 (true, 3) (false, 1) (false, 2)
def B := BB3_matrix {l} 6 (false, 3) (true, 1) (true, 2)
def H := A.hstack_fin B
def S := B.transpose.hstack_fin A.transpose
theorem evaluated : GrowthSearchCertificate.singletonCertificate H S {d} {d} = true := by
  {'decide' if method == 'kernel' else 'native_decide'}
end ReferenceFeasibility
#print axioms ReferenceFeasibility.evaluated
''')
    cmd = ['lake', '--dir', str(lake_dir), 'env', 'lean', str(source)]
    start = time.monotonic()
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, start_new_session=True)
    timed_out = False
    try:
        log, _ = proc.communicate(timeout=a.timeout)
    except subprocess.TimeoutExpired:
        timed_out = True
        os.killpg(proc.pid, signal.SIGTERM)
        try:
            log, _ = proc.communicate(timeout=5)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            log, _ = proc.communicate()
    elapsed = time.monotonic() - start
    (out / f'{name}.log').write_text(log)
    result = dict(n=n, bound=d, cutoff=d-1, fuel=d, method=method,
                  status='TIMEOUT_INCONCLUSIVE' if timed_out else
                  ('PROOF_CHECKED' if proc.returncode == 0 else 'FAILED_INCONCLUSIVE'),
                  exit_code=proc.returncode, wall_seconds=elapsed,
                  source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                  command=cmd)
    results.append(result)
    summary = dict(purpose='bounded proof-evaluation feasibility; no BB784 extrapolation',
                   roots='all singleton roots', selector='first unsatisfied check',
                   rules='size, overlap, maxcover; conservative zero-syndrome halt',
                   node_count=None, timeout_seconds=a.timeout, lean_version=version,
                   source_commit=head, source_hashes=source_hashes, compiled_module_hashes=compiled_hashes,
                   runner_sha256=runner_hash, lake_dir=str(lake_dir),
                   results=results)
    (out / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(json.dumps(result), flush=True)
