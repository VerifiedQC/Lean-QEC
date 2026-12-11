"""Execute one deterministic diagnostic group; never promotes output to a proof."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys
import time

workspace = Path(__file__).resolve().parents[2]
out = workspace / 'Lean-QEC-growth/evidence/growth-bb784/split-root0-sample6'
group = int(sys.argv[1])
assert 0 <= group < 4
build = json.loads((out / 'build.json').read_text())
assert hashlib.sha256((out / 'Run').read_bytes()).hexdigest() == build['executable_sha256']
command = [str(out / 'Run'), 'sample', '252', str(63 * group), '50']
started = time.monotonic()
print('SAMPLE START', group, command, flush=True)
with (out / f'group-{group}.log').open('w') as log:
    child = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT)
    timed_out = False
    try:
        code = child.wait(timeout=21600)
    except subprocess.TimeoutExpired:
        timed_out = True
        child.terminate()
        try:
            code = child.wait(timeout=5)
        except subprocess.TimeoutExpired:
            child.kill()
            code = child.wait()
summary = {
    'group': group, 'command': command, 'exit_code': code, 'timeout': timed_out,
    'wall_seconds': time.monotonic() - started,
    'build_sha256': hashlib.sha256((out / 'build.json').read_bytes()).hexdigest(),
    'concurrent': 'other sample groups and original root0; not isolated throughput',
}
(out / f'group-{group}.json').write_text(json.dumps(summary, indent=2) + '\n')
print('SAMPLE END', json.dumps(summary), flush=True)
