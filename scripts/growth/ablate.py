"""Bounded rule-removal experiments; incomplete outputs are not exclusions."""
import argparse, hashlib, json, os, subprocess
from pathlib import Path
ROOT=Path(__file__).resolve().parent
p=argparse.ArgumentParser();p.add_argument('--output',required=True,type=Path);p.add_argument('--node-limit',type=int,default=10000000);a=p.parse_args()
assert a.node_limit>0
out=a.output.resolve();out.mkdir(parents=True,exist_ok=False)
exe=out/'search';subprocess.run(['c++','-O3','-std=c++17',str(ROOT/'search.cpp'),'-o',str(exe)],check=True)
subprocess.run(['python3',str(ROOT/'matrices.py'),'784','z',str(out/'z.txt')],check=True)
flags=['BB_NO_REFLECTION','BB_NO_EARLIER','BB_NO_MAXCOVER','BB_NO_PAIRS']
variants={'all_rules':[],**{f.lower():[f] for f in flags},'paper_four_rules':flags}
results={}
for name,disabled in variants.items():
 env=dict(os.environ,BB_PART='0',BB_PARTS='10')
 for key in flags+['BB_NO_SYMMETRY']:env.pop(key,None)
 for key in disabled:env[key]='1'
 with (out/f'{name}.json').open('w') as f,(out/f'{name}.log').open('w') as log:
  code=subprocess.run([str(exe),str(out/'z.txt'),'23','4',str(a.node_limit),'28','14'],env=env,stdout=f,stderr=log).returncode
 assert code in (0,3), (name,code)
 result=json.loads((out/f'{name}.json').read_text());result['disabled']=disabled;results[name]=result
 print(name,result['status'],result['nodes'],flush=True)
(out/'summary.json').write_text(json.dumps({'source_sha256':hashlib.sha256((ROOT/'search.cpp').read_bytes()).hexdigest(),'part':0,'parts':10,'node_limit':a.node_limit,'lean_lower_bound':False,'results':results},indent=2)+'\n')
