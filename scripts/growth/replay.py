"""Reproduce the untrusted BB784 search; this does not certify a Lean lower bound."""
import argparse,concurrent.futures,hashlib,json,os,subprocess,time
from pathlib import Path
ROOT=Path(__file__).resolve().parent
p=argparse.ArgumentParser();p.add_argument('--output',type=Path,required=True);p.add_argument('--jobs',type=int,default=10);p.add_argument('--node-limit',type=int,default=2000000000);a=p.parse_args()
assert a.jobs>0 and a.node_limit>0
out=a.output.resolve();out.mkdir(parents=True,exist_ok=False)
exe=out/'search';subprocess.run(['c++','-O3','-std=c++17',str(ROOT/'search.cpp'),'-o',str(exe)],check=True)
for sector in ['x','z']:subprocess.run(['python3',str(ROOT/'matrices.py'),'784',sector,str(out/f'{sector}.txt')],check=True)
def read(path):return [set(map(int,l.split()[1:])) for l in path.read_text().splitlines()[1:]]
x,z=read(out/'x.txt'),read(out/'z.txt');h=392
inv=lambda q: ((28-q//14)%28)*14+(14-q%14)%14
perm=lambda q:(1-q//h)*h+inv(q%h)
assert all({perm(q) for q in z[inv(i)]}==x[i] for i in range(h))
assert all({perm(q) for q in z[h+inv(i)]}==x[h+i] for i in range(h))
# Positive control: find, then independently verify, a weight-24 logical vector.
clean_env=dict(os.environ)
for key in ['BB_NO_SYMMETRY','BB_NO_REFLECTION','BB_NO_EARLIER','BB_NO_MAXCOVER','BB_NO_PAIRS']:
 clean_env.pop(key,None)
control_env=dict(clean_env,BB_PART='0',BB_PARTS='10')
with (out/'positive.json').open('w') as f,(out/'positive.log').open('w') as log:
 subprocess.run([str(exe),str(out/'z.txt'),'24','4',str(a.node_limit),'28','14'],stdout=f,stderr=log,env=control_env,check=True)
positive=json.loads((out/'positive.json').read_text())
qs=positive['support'];assert positive['status']=='counterexample' and len(qs)==len(set(qs))==24
assert all(0<=q<784 for q in qs)
assert all(len(set(qs)&row)%2==0 for row in z[:h])
def rank(rows):
 basis={}
 for row in rows:
  value=sum(1<<q for q in row)
  while value:
   p=value.bit_length()-1
   if p not in basis: basis[p]=value;break
   value ^= basis[p]
 return len(basis)
assert rank(z[h:]+[set(qs)])==rank(z[h:])+1
start=time.monotonic()
def worker(i):
 env=dict(clean_env,BB_PART=str(i),BB_PARTS=str(a.jobs))
 with (out/f'{i}.json').open('w') as f,(out/f'{i}.log').open('w') as log:
  return subprocess.run([str(exe),str(out/'z.txt'),'23','4',str(a.node_limit),'28','14'],stdout=f,stderr=log,env=env).returncode
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:codes=list(pool.map(worker,range(a.jobs)))
rows=[json.loads((out/f'{i}.json').read_text()) for i in range(a.jobs)]
complete=all(c==0 for c in codes) and all(r['status']=='excluded' for r in rows)
for i in range(a.jobs):
 log=(out/f'{i}.log').read_text().splitlines();roots=int(next(s.split()[1] for s in log if s.startswith('cycle_orbits ')))
 expected=len(range(i,roots,a.jobs));done=[s for s in log if s.startswith('cycles_done ')]
 complete &= (int(done[-1].split()[1]) if done else 0)==expected
result={'status':'UNTRUSTED_SEARCH_COMPLETE' if complete else 'INCOMPLETE_OR_COUNTEREXAMPLE','lean_lower_bound':False,'wall_seconds':time.monotonic()-start,'nodes':sum(r['nodes'] for r in rows),'source_sha256':hashlib.sha256((ROOT/'search.cpp').read_bytes()).hexdigest(),'requested_cutoff':23,'sector_permutation_checked':True,'positive_control_checked':True,'workers':rows}
(out/'receipt.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
raise SystemExit(0 if complete else 1)
