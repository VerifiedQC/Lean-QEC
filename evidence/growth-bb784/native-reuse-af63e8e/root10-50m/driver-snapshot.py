"""Diagnostic only: reuse the archived a2d2101 dependency objects; rebuild the entry point."""
from pathlib import Path
import gzip, hashlib, importlib.util, json, os, signal, subprocess, time
W=Path(__file__).resolve().parents[2];repo=W/'Lean-QEC-growth';lake=W/'Lean-QEC-distance'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb') as stream:
  for c in iter(lambda:stream.read(1048576),b''):h.update(c)
 return h.hexdigest()
def load_module(name,path):
 spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
runner=load_module('sparse_runner',repo/'scripts/growth/evaluate_sparse.py')
builder=load_module('native_builder',repo/'scripts/growth/build_native.py')
state=builder.repository_state();assert state['commit'].startswith('af63e8e') and not state['source_dirty']
base=repo/'evidence/growth-bb784/native-bb784'
receipt=base/'run-20/native-build.json.gz';prior=json.loads(gzip.decompress(receipt.read_bytes()))
out=repo/'evidence/growth-bb784/native-reuse-af63e8e/root10-50m';out.mkdir(parents=True,exist_ok=False)
(out.parent/'.gitignore').write_text('**/Run\n')
source,count=runner.generate(base/'matrix.txt',23,base/'root-10.json',50000000);assert count==1
src=out/'Run.lean';src.write_text(source)
cache=W/'reports/qec-native-review';c=cache/'root10-50m.c';obj=cache/'root10-50m.o';exe=out/'Run'
prefix=Path(subprocess.check_output(['lake','env','lean','--print-prefix'],cwd=lake,text=True).strip());leanc=prefix/'bin/leanc'
print('COMPILING ENTRY',flush=True)
commands=[['lake','env','lean','--root='+str(out),'-c',str(c),str(src)],
          [str(leanc),'-c','-O3',str(c),'-o',str(obj)]]
for i,cmd in enumerate(commands):
 with (out/f'entry-build-{i}.log').open('w') as f:subprocess.run(cmd,cwd=lake,stdout=f,stderr=subprocess.STDOUT,check=True)
modules=[]
for entry in prior['modules']:
 if Path(entry['source']).name=='Diagnostic.c':continue
 p=Path(entry['object']);assert p.is_file(),p
 current_c=Path(entry['source']);assert current_c.is_file() and sha(current_c)==entry['sha256'],current_c
 modules.append(dict(entry,object_sha256=sha(p)))
rsp=cache/'root10-50m-link.rsp';rsp.write_text('\n'.join(json.dumps(p) for p in [str(obj),*[m['object'] for m in modules]])+'\n')
link=[str(leanc),'-O3','-o',str(exe),'@'+str(rsp),'-lLake'];commands.append(link)
print('LINKING',len(modules),'REUSED DEPENDENCY OBJECTS',flush=True)
with (out/'link.log').open('w') as f:subprocess.run(link,stdout=f,stderr=subprocess.STDOUT,check=True)
manifest=dict(method='diagnostic: archived dependency-object reuse, fresh entry only',
 source_state=state,driver=str(Path(__file__).resolve()),driver_sha256=sha(__file__),
 dependency_receipt=str(receipt.relative_to(repo)),dependency_receipt_sha256=sha(receipt),
 original_source_checkpoint='a2d2101',fresh_project_module_regeneration=False,
 source_sha256=sha(src),entry_c_sha256=sha(c),entry_object_sha256=sha(obj),
 executable_sha256=sha(exe),module_count=len(modules),modules=modules,commands=commands,
 limit=50000000,root_export_index=10)
packed=gzip.compress((json.dumps(manifest,indent=2)+'\n').encode(),mtime=0);(out/'build-reuse.json.gz').write_bytes(packed)
print('SEARCH START',time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),flush=True)
start=time.monotonic();timed_out=False
with (out/'run.log').open('w') as f:
 proc=subprocess.Popen([str(exe)],stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
 try:code=proc.wait(timeout=9000)
 except subprocess.TimeoutExpired:
  timed_out=True;os.killpg(proc.pid,signal.SIGTERM)
  try:code=proc.wait(timeout=5)
  except subprocess.TimeoutExpired:os.killpg(proc.pid,signal.SIGKILL);code=proc.wait()
text=(out/'run.log').read_text()
status='TIMEOUT_INCONCLUSIVE' if timed_out else ('NODE_LIMIT_INCONCLUSIVE' if 'LIMIT_EXHAUSTED ' in text else ('EXECUTED' if code==0 and 'RESULT ' in text else 'FAILED_INCONCLUSIVE'))
summary=dict(method=manifest['method'],status=status,source_commit=state['commit'],repository_start=state,repository_end=builder.repository_state(),
 driver_sha256=sha(__file__),build_manifest='build-reuse.json.gz',build_manifest_sha256=sha(out/'build-reuse.json.gz'),
 source_sha256=sha(src),executable_sha256=sha(exe),node_limit=50000000,root_export_index=10,
 execution_context='root10 and root0 may run concurrently; not isolated throughput',cpp_reference_nodes=4423899,wall_seconds=time.monotonic()-start,exit_code=code,command=[str(exe)])
(out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print('SEARCH END',json.dumps(summary),flush=True)
print(text,flush=True)
