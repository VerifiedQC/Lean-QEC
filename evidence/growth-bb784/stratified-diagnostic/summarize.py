"""Summarize completed observations; censored/missing samples block estimates."""
from pathlib import Path
import json,re,statistics
O=Path(__file__).resolve().parent;E=O.parent;inp=json.loads((O/'input.json').read_text())
def fields(line):return dict(re.findall(r'(\w+)=([^ ]+)',line))
def root(i):
 name=f'root-{i}';p=O/(name+'.log')
 if not p.exists():return dict(root=i,status='PENDING')
 rows=[fields(s) for s in p.read_text().splitlines() if s.startswith('ROOT ')]
 if not rows:return dict(root=i,status='RUNNING_OR_FAILED')
 a=rows[-1]
 if a['status']=='UNKNOWN':
  hp=O/(name+'-50m.log')
  more=[fields(s) for s in hp.read_text().splitlines() if s.startswith('ROOT ')] if hp.exists() else []
  if more:a=more[-1];name+='-50m'
  elif hp.exists():return dict(root=i,status='RETRY_RUNNING',previous_observation=a,retry_cap=50000000)
 status=O/(name+'.json')
 if not status.exists() or json.loads(status.read_text())['exit_code']!=0:return dict(root=i,status='UNCONFIRMED',observation=a)
 if a['status']=='COMPLETE':assert a['accepted']=='true',a
 return a
result={'diagnostic_only':True,'strata':[]}
old=json.loads((E/'split-root0-sample6/sample-summary.json').read_text())
oldsecs=sum(json.loads((E/f'split-root0-sample6/group-{g}.json').read_text())['wall_seconds'] for g in range(4))
result['strata'].append(dict(length=3,roots=[0],population=1,sample_jobs=200,frontier=12791,completed=200,unknown=0,estimated_nodes=old['completed_mean']*12791,estimated_serial_seconds=oldsecs*12791/200,timing_basis='old group elapsed includes setup, concurrent observations'))
observed=[];sizes=[];finished=True
for g in range(4):
 p=O/f'root1-group-{g}.log';receipt=O/f'root1-group-{g}.json'
 if not p.exists():finished=False;continue
 for s in p.read_text().splitlines():
  if s.startswith('PLAN '):sizes.append(int(fields(s)['frontier']))
  if s.startswith('SUBTASK '):observed.append(fields(s))
 if not receipt.exists() or json.loads(receipt.read_text())['exit_code']!=0:finished=False
if sizes:assert len(set(sizes))==1
if finished:
 assert len(observed)==200 and len({int(x['index']) for x in observed})==200
 assert {int(x['index']) for x in observed}=={j*sizes[0]//200 for j in range(200)}
complete=[a for a in observed if a['status']=='COMPLETE'];unknown=[a for a in observed if a['status']=='UNKNOWN']
assert all(a['accepted']=='true' for a in complete)
row=dict(length=3,roots=[1],population=1,frontier=sizes[0] if sizes else None,sample_jobs=200,completed=len(complete),unknown=len(unknown),finished=finished)
if finished and not unknown:
 row.update(estimated_nodes=statistics.mean(int(a['nodes']) for a in complete)*sizes[0],estimated_serial_seconds=sum(int(a['search_ms']) for a in complete)/1000*sizes[0]/200)
result['strata'].append(row)
result['strata'].append(dict(length=5,population=21,sample_roots=[10,20],completed=2,unknown=0,observed_nodes=[9035605,12764291],estimated_nodes=(9035605+12764291)/2*21,estimated_serial_seconds=(1091.867+1462.603)/2*21,timing_basis='previous complete-root diagnostic search_ms; two convenience samples'))
for k in [6,7]:
 obs=[root(i) for i in inp['selected'][str(k)]];complete=[a for a in obs if a['status']=='COMPLETE']
 row=dict(length=k,population=len(inp['strata'][str(k)]),observations=obs,completed=len(complete),unknown=sum(a['status']=='UNKNOWN' for a in obs))
 if len(complete)==6:
  row.update(estimated_nodes=statistics.mean(int(a['nodes']) for a in complete)*row['population'],estimated_serial_seconds=statistics.mean(int(a['search_ms']) for a in complete)/1000*row['population'])
 result['strata'].append(row)
if all('estimated_nodes' in r for r in result['strata']):
 result['total_estimated_nodes']=sum(r['estimated_nodes'] for r in result['strata'])
 result['ideal_4way_wall_hours_scenario']=sum(r['estimated_serial_seconds'] for r in result['strata'])/4/3600
result['limitations']='Deterministic/convenience samples, not unbiased estimates or bounds. Timing under concurrency; excludes formal proof compilation and kernel checking except old root0 group setup. Censored or missing strata prevent a full estimate. No formal acceptance facts.'
(O/'sample-summary.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
