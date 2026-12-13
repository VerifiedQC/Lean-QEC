"""Bounded diagnostics requested by reviewer; never a formal acceptance run."""
from pathlib import Path
import concurrent.futures,hashlib,json,subprocess,time
W=Path(__file__).resolve().parents[2];O=W/'Lean-QEC-growth/evidence/growth-bb784/stratified-diagnostic'
build=json.loads((O/'build.json').read_text());inp=json.loads((O/'input.json').read_text())
assert hashlib.sha256((O/'Run').read_bytes()).hexdigest()==build['executable_sha256']
jobs=[('root-'+str(i),['root',str(i),'1000000'],1200) for k in ['6','7'] for i in inp['selected'][k]]
jobs += [('root1-group-'+str(g),['sample','1',str(g)],7200) for g in range(4)]
def run(job):
 name,args,timeout=job;cmd=[str(O/'Run'),*args];start=time.monotonic();timed=False
 print('START',name,flush=True)
 with (O/(name+'.log')).open('w') as log:
  p=subprocess.Popen(cmd,stdout=log,stderr=subprocess.STDOUT)
  try:rc=p.wait(timeout=timeout)
  except subprocess.TimeoutExpired:
   timed=True;p.terminate()
   try:rc=p.wait(timeout=5)
   except subprocess.TimeoutExpired:p.kill();rc=p.wait()
 data=dict(name=name,args=args,exit_code=rc,timeout=timed,wall_seconds=time.monotonic()-start,build_sha256=hashlib.sha256((O/'build.json').read_bytes()).hexdigest(),concurrency='up to four diagnostics plus existing root0; not isolated throughput')
 (O/(name+'.json')).write_text(json.dumps(data,indent=2)+'\n');print('END',json.dumps(data),flush=True)
 if args[0]=='root' and args[2]=='1000000' and rc==0 and 'status=UNKNOWN' in (O/(name+'.log')).read_text():
  data['rerun']=run((name+'-50m',['root',args[1],'50000000'],7200))
  (O/(name+'.json')).write_text(json.dumps(data,indent=2)+'\n')
 return data
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
 results=list(pool.map(run,jobs))
(O/'results.json').write_text(json.dumps(results,indent=2)+'\n')
print('ALL DIAGNOSTICS FINISHED',flush=True)
