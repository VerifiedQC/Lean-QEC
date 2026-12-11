"""Export UNTRUSTED diagnostic cycle representatives, without running exclusion."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--matrix', type=Path, required=True)
p.add_argument('--cutoff', type=int, required=True)
p.add_argument('--l', type=int, required=True)
p.add_argument('--m', type=int, required=True)
p.add_argument('--output', type=Path, required=True)
a = p.parse_args()
a.output.mkdir(parents=True, exist_ok=False)
out = a.output.resolve()
original = (ROOT/'scripts/growth/search.cpp').read_text()
marker = '  for(auto &v:ordered){if(index++%parts!=part)continue;'
assert original.count(marker) == 1
export = '''  { std::ofstream out(std::getenv("BB_CYCLE_EXPORT"));
    out << "["; bool first=true;
    for (auto &v:ordered) { if(!first) out << ","; first=false; out << "[";
      for(size_t i=0;i<v.size();++i) out << (i?",":"") << v[i]; out << "]"; }
    out << "]\\n"; out.close(); if(!out) std::exit(2);
    std::cout << "cycle export only; no exclusion executed\\n"; std::exit(0); }
'''
source = original.replace(marker, export+marker)
(out/'export.cpp').write_text(source)
subprocess.run(['c++','-std=c++17','-O2',str(out/'export.cpp'),'-o',str(out/'export')],check=True)
env = {k:v for k,v in os.environ.items() if not k.startswith('BB_')}
env['BB_CYCLE_EXPORT'] = str(out/'cycles.json')
cmd = [str(out/'export'),str(a.matrix.resolve()),str(a.cutoff),'4','1',str(a.l),str(a.m)]
r = subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=60)
(out/'export.log').write_text(r.stdout)
r.check_returncode()
cycles = json.loads((out/'cycles.json').read_text())
lines = a.matrix.read_text().splitlines()
n, checks, stabilizers = map(int, lines[0].split())
stabs = [set(map(int, line.split()[1:])) for line in lines[1+checks:]]
assert len(stabs) == stabilizers
valid = [support for support in cycles if all(2*len(set(support)&row) <= len(row) for row in stabs)]
(out/'valid-cycles.json').write_text(json.dumps(valid)+'\n')
(out/'filter.json').write_text(json.dumps(dict(exported=len(cycles), valid_overlap=len(valid),
    removed=len(cycles)-len(valid), rule='2*overlap <= stabilizer weight', coverage_proved=False),indent=2)+'\n')
(out/'summary.json').write_text(json.dumps(dict(status='ROOTS_EXPORTED_NO_EXCLUSION',
    source_sha256=hashlib.sha256(original.encode()).hexdigest(),
    instrumented_sha256=hashlib.sha256(source.encode()).hexdigest(),
    matrix_sha256=hashlib.sha256(a.matrix.read_bytes()).hexdigest(),
    count=len(cycles),command=cmd,coverage_proved=False),indent=2)+'\n')
print('Untrusted cycle representatives:',len(cycles))
