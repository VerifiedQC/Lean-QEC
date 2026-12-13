"""Enumerate BB784 root-0 split sizes only; no subtree searches."""
from pathlib import Path
import hashlib
import json
import os
import signal
import subprocess
import sys
import time

workspace = Path(__file__).resolve().parents[2]
repo = workspace / 'Lean-QEC-growth'
lake = workspace / 'Lean-QEC-distance'
sys.path.insert(0, str(repo / 'scripts/growth'))
from prepare_split import generate_split

base = repo / 'evidence/growth-bb784/native-bb784'
out = repo / 'evidence/growth-bb784/split-root0-depths'
out.mkdir(exist_ok=True)
for depth in range(4, 9):
    target = out / str(depth)
    target.mkdir(exist_ok=False)
    source = generate_split(base / 'matrix.txt', 23, base / 'root-0.json', depth, 8, 1000000)
    path = target / 'SplitRun.lean'
    path.write_text(source)
    command = ['lake', 'env', 'lean', '--run', str(path)]
    started = time.monotonic()
    timed_out = False
    with (target / 'plan.log').open('w') as log:
        child = subprocess.Popen(command, cwd=lake, stdout=log, stderr=subprocess.STDOUT,
                                 start_new_session=True)
        try:
            code = child.wait(timeout=300)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(child.pid, signal.SIGTERM)
            try:
                code = child.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(child.pid, signal.SIGKILL)
                code = child.wait()
    result = {'depth': depth, 'exit_code': code, 'timeout': timed_out,
              'wall_seconds': time.monotonic() - started,
              'source_sha256': hashlib.sha256(source.encode()).hexdigest(),
              'mode': 'bytecode plan only; no subtree searches', 'command': command}
    (target / 'summary.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result), flush=True)
    print((target / 'plan.log').read_text(), flush=True)
    if code != 0:
        print('Stopping deeper enumeration after failure; inspect before increasing resources.', flush=True)
        break
