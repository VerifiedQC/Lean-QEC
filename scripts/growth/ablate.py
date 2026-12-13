"""Bounded rule-removal experiments; incomplete outputs are not exclusions."""
import argparse, concurrent.futures, hashlib, json, os, subprocess
from pathlib import Path
ROOT=Path(__file__).resolve().parent
FLAGS=['BB_NO_REFLECTION','BB_NO_EARLIER','BB_NO_MAXCOVER','BB_NO_PAIRS']
VARIANTS={'all_rules':[],**{f.lower():[f] for f in FLAGS},'paper_four_rules':FLAGS}
p=argparse.ArgumentParser()
p.add_argument('--output',required=True,type=Path)
p.add_argument('--node-limit',type=int,default=5000000000)
p.add_argument('--parts',type=int,default=10)
p.add_argument('--jobs',type=int,default=10)
p.add_argument('--timeout',type=int,default=3600)
p.add_argument('--variants',nargs='+',choices=list(VARIANTS),default=['bb_no_pairs','bb_no_maxcover'])
a=p.parse_args();assert min(a.node_limit,a.parts,a.jobs,a.timeout)>0
out=a.output.resolve();out.mkdir(parents=True,exist_ok=False)
exe=out/'search';subprocess.run(['c++','-O3','-std=c++17',str(ROOT/'search.cpp'),'-o',str(exe)],check=True)
subprocess.run(['python3',str(ROOT/'matrices.py'),'784','z',str(out/'z.txt')],check=True)
results={}
for name in a.variants:
 disabled=VARIANTS[name];folder=out/name;folder.mkdir()
 def worker(part):
  env=dict(os.environ,BB_PART=str(part),BB_PARTS=str(a.parts))
  for key in FLAGS+['BB_NO_SYMMETRY']:env.pop(key,None)
  for key in disabled:env[key]='1'
  path=folder/f'{part}.json';logpath=folder/f'{part}.log'
  with path.open('w') as f,logpath.open('w') as log:
   try:
    code=subprocess.run([str(exe),str(out/'z.txt'),'23','4',str(a.node_limit),'28','14'],env=env,stdout=f,stderr=log,timeout=a.timeout).returncode
   except subprocess.TimeoutExpired:
    return {'status':'timeout','part':part,'complete':False}
  if code not in (0,3):return {'status':'error','code':code,'part':part,'complete':False}
  result=json.loads(path.read_text());lines=logpath.read_text().splitlines()
  roots=int(next(s.split()[1] for s in lines if s.startswith('cycle_orbits ')))
  done=[s for s in lines if s.startswith('cycles_done ')]
  completed=int(done[-1].split()[1]) if done else 0
  expected=len(range(part,roots,a.parts))
  result.update(part=part,cycles_done=completed,cycles_expected=expected,
    complete=code==0 and result['status']=='excluded' and completed==expected)
  return result
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
  workers=list(pool.map(worker,range(a.parts)))
 result={'disabled':disabled,'complete':all(w['complete'] for w in workers),'workers':workers}
 results[name]=result
 (folder/'summary.json').write_text(json.dumps(result,indent=2)+'\n')
 print(name,'complete' if result['complete'] else 'INCOMPLETE',flush=True)
 summary={'source_sha256':hashlib.sha256((ROOT/'search.cpp').read_bytes()).hexdigest(),
  'parts':a.parts,'node_limit_per_part':a.node_limit,'timeout_per_part':a.timeout,
  'lean_lower_bound':False,'results':results}
 (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
