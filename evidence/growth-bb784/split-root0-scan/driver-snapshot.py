"""Root-0 per-index diagnostic: verified hash reuse, fresh scan entry, no theorem."""
from pathlib import Path
import gzip
import hashlib
import json
import subprocess
import time

WORKSPACE = Path(__file__).resolve().parents[2]
REPO = WORKSPACE / 'Lean-QEC-growth'
LAKE = WORKSPACE / 'Lean-QEC-distance'
OUT = REPO / 'evidence/growth-bb784/split-root0-scan'
CACHE = WORKSPACE / 'reports/qec-worker-overhead'


def sha(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1048576), b''):
            digest.update(block)
    return digest.hexdigest()


def repo_state():
    return {
        'commit': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=REPO, text=True).strip(),
        'source_status': subprocess.check_output(
            ['git', 'status', '--porcelain', '--', 'LeanQEC', 'scripts/growth'],
            cwd=REPO, text=True).splitlines(),
    }


start_state = repo_state()
assert not start_state['source_status'], start_state
assert sha(OUT / 'SplitRun.lean') == json.loads((OUT / 'input.json').read_text())['source_sha256']
split_source = REPO / 'LeanQEC/Stabilizer/GrowthSearchSparseSplit.lean'
assert split_source.read_bytes() == subprocess.check_output(
    ['git', 'show', '2ebbedc:LeanQEC/Stabilizer/GrowthSearchSparseSplit.lean'], cwd=REPO)
receipt = REPO / 'evidence/growth-bb784/worker-overhead-2ebbedc/manifest.json.gz'
prior = json.loads(gzip.decompress(receipt.read_bytes()))
for entry in prior['modules']:
    assert sha(entry['source']) == entry['sha256']
    assert sha(entry['object']) == entry['object_sha256']
assert sha(CACHE / 'Split.o') == prior['files']['Split.o']
assert sha(CACHE / 'Split.c') == prior['files']['Split.c']
prefix = Path(subprocess.check_output(
    ['lake', 'env', 'lean', '--print-prefix'], cwd=LAKE, text=True).strip())
cc = prefix / 'bin/leanc'
commands = [
    ['lake', 'env', 'lean', '--root=' + str(OUT), '-c', str(CACHE / 'Scan.c'), str(OUT / 'SplitRun.lean')],
    [str(cc), '-c', '-O3', str(CACHE / 'Scan.c'), '-o', str(CACHE / 'Scan.o')],
]
for index, command in enumerate(commands):
    with (OUT / f'build-{index}.log').open('w') as log:
        subprocess.run(command, cwd=LAKE, stdout=log, stderr=subprocess.STDOUT, check=True)
objects = [str(CACHE / 'Scan.o'), str(CACHE / 'Split.o')]
objects += [entry['object'] for entry in prior['modules']]
rsp = CACHE / 'scan-link.rsp'
rsp.write_text('\n'.join(json.dumps(path) for path in objects) + '\n')
link = [str(cc), '-O3', '-o', str(OUT / 'Run'), '@' + str(rsp), '-lLake']
with (OUT / 'link.log').open('w') as log:
    subprocess.run(link, stdout=log, stderr=subprocess.STDOUT, check=True)
manifest = {
    'method': 'diagnostic archived objects plus hash-checked Split.o, fresh scan entry',
    'repository_start': start_state,
    'dependency_receipt_sha256': sha(receipt),
    'source_sha256': sha(OUT / 'SplitRun.lean'),
    'driver_sha256': sha(__file__),
    'entry_c_sha256': sha(CACHE / 'Scan.c'),
    'entry_object_sha256': sha(CACHE / 'Scan.o'),
    'split_object_sha256': sha(CACHE / 'Split.o'),
    'executable_sha256': sha(OUT / 'Run'),
    'commands': commands + [link],
    'concurrent_root0_unsplit': True,
}
(OUT / 'build.json').write_text(json.dumps(manifest, indent=2) + '\n')
print('SCAN START', time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()), flush=True)
started = time.monotonic()
with (OUT / 'run.log').open('w') as log:
    process = subprocess.Popen([str(OUT / 'Run'), 'scan'], stdout=log, stderr=subprocess.STDOUT)
    timed_out = False
    try:
        code = process.wait(timeout=21600)
    except subprocess.TimeoutExpired:
        timed_out = True
        process.terminate()
        try:
            code = process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            process.kill()
            code = process.wait()
summary = {
    'exit_code': code, 'timed_out': timed_out,
    'wall_seconds': time.monotonic() - started,
    'repository_end': repo_state(), 'build_sha256': sha(OUT / 'build.json'),
}
(OUT / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
print('SCAN END', json.dumps(summary), flush=True)
