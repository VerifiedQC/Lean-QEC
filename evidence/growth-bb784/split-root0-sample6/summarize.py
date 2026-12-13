"""Validate the four fixed sample groups and summarize completed observations."""
from pathlib import Path
import hashlib
import json
import re
import statistics

root = Path(__file__).resolve().parent


def sha(path):
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1048576), b''):
            digest.update(block)
    return digest.hexdigest()


build = json.loads((root / 'build.json').read_text())
assert sha(root / 'SplitRun.lean') == build['source_sha256']
assert sha(root / 'sample6-build.py') == build['driver_sha256']
records = {}
for group in range(4):
    receipt = json.loads((root / f'group-{group}.json').read_text())
    assert receipt['exit_code'] == 0 and not receipt['timeout']
    assert receipt['build_sha256'] == sha(root / 'build.json')
    assert receipt['command'][1:] == ['sample', '252', str(63 * group), '50']
    lines = (root / f'group-{group}.log').read_text().splitlines()
    assert lines[0] == f'SAMPLE stride=252 phase={63 * group} requested=50 selected=50'
    expected = [63 * group + 252 * j for j in range(50)]
    seen = []
    for line in lines[1:]:
        match = re.fullmatch(r'SUBTASK index=(\d+) status=COMPLETE accepted=(true|false) nodes=(\d+)', line)
        if match:
            index = int(match[1])
            item = {'index': index, 'status': 'COMPLETE', 'accepted': match[2] == 'true', 'nodes': int(match[3])}
        else:
            match = re.fullmatch(r'SUBTASK index=(\d+) status=UNKNOWN node_limit=1000000', line)
            assert match, line
            index = int(match[1])
            item = {'index': index, 'status': 'UNKNOWN'}
        assert index not in records
        seen.append(index)
        records[index] = item
    assert seen == expected
assert sorted(records) == [63 * j for j in range(200)]
completed = [item for item in records.values() if item['status'] == 'COMPLETE']
counts = [item['nodes'] for item in completed]
summary = {
    'sampling': 'deterministic indices 63*j, j=0..199; not a random sample',
    'frontier_size': 12791, 'sample_size': 200, 'cap_per_job': 1000000,
    'completed': len(completed), 'unknown': 200 - len(completed),
    'accepted': sum(item['accepted'] for item in completed),
    'completed_node_sum': sum(counts),
    'completed_mean': statistics.mean(counts),
    'completed_median': statistics.median(counts),
    'completed_max': max(counts),
    'largest_completed': sorted(completed, key=lambda item: item['nodes'], reverse=True)[:10],
    'scope': 'diagnostic sample only; no statement about the largest unobserved job or full exclusion',
    'concurrent': True,
}
(root / 'sample-summary.json').write_text(json.dumps(summary, indent=2) + '\n')
print(json.dumps(summary, indent=2))
