from pathlib import Path
import subprocess,json,gzip,hashlib
W=Path(__file__).resolve().parents[2];out=Path(__file__).resolve().parent;lake=W/'Lean-QEC-distance'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
prefix=Path(subprocess.check_output(['lake','env','lean','--print-prefix'],cwd=lake,text=True).strip());cc=prefix/'bin/leanc'
receipt=W/'Lean-QEC-growth/evidence/growth-bb784/native-bb784/run-20/native-build.json.gz'
prior=json.loads(gzip.decompress(receipt.read_bytes()));modules=[]
for e in prior['modules']:
 if Path(e['source']).name=='Diagnostic.c':continue
 assert sha(e['source'])==e['sha256']
 assert Path(e['object']).exists()
 modules.append(dict(e,object_sha256=sha(e['object'])))
for name in ['Split','Probe']:
 with (out/(name+'-compile.log')).open('w') as f:subprocess.run([str(cc),'-c','-O3',str(out/(name+'.c')),'-o',str(out/(name+'.o'))],stdout=f,stderr=subprocess.STDOUT,check=True)
rsp=out/'link.rsp';rsp.write_text('\n'.join(json.dumps(str(p)) for p in [out/'Probe.o',out/'Split.o',*[e['object'] for e in modules]])+'\n')
with (out/'link.log').open('w') as f:subprocess.run([str(cc),'-O3','-o',str(out/'Probe'),'@'+str(rsp),'-lLake'],stdout=f,stderr=subprocess.STDOUT,check=True)
manifest=dict(method='diagnostic cached dependency objects, fresh Split and Probe',dependency_receipt_sha256=sha(receipt),modules=modules,files={name:sha(out/name) for name in ['Probe.lean','Split.c','Probe.c','Split.o','Probe.o','Probe','build.py']})
(out/'manifest.json.gz').write_bytes(gzip.compress(json.dumps(manifest,indent=2).encode(),mtime=0))
with (out/'run.log').open('w') as f:subprocess.run([str(out/'Probe')],stdout=f,stderr=subprocess.STDOUT,timeout=120,check=True)
print((out/'run.log').read_text())
