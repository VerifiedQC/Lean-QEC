"""Compare the untrusted search with exhaustive vector enumeration on small CSS inputs."""
import json,os,random,subprocess,tempfile,sys
from pathlib import Path
rng=random.Random(784)
exe=sys.argv[1] if len(sys.argv)>1 else '/tmp/bb-growth-validated'
for trial in range(80):
 n=8
 checks=[rng.randrange(1<<n) for _ in range(3)]
 kernel=[x for x in range(1<<n) if all(bin(x&r).count("1")%2==0 for r in checks)]
 stabilizers=rng.sample(kernel,min(2,len(kernel)))
 span={0}
 for r in stabilizers:span|={x^r for x in list(span)}
 logical=[x for x in kernel if x not in span]
 if not logical:continue
 d=min(bin(x).count("1") for x in logical)
 rows=checks+stabilizers
 with tempfile.TemporaryDirectory() as td:
  p=Path(td)/'matrix.txt';p.write_text(f'{n} {len(checks)} {len(stabilizers)}\n'+''.join(str(bin(r).count("1"))+' '+' '.join(str(q) for q in range(n) if r>>q&1)+'\n' for r in rows))
  for mode in [0,2,3]:
   for w in [d-1,d]:
    run=subprocess.run([exe,str(p),str(w),str(mode),'1000000'],env=dict(os.environ,BB_NO_SYMMETRY='1'),capture_output=True,text=True,check=True)
    result=json.loads(run.stdout)
    assert result['status']==('excluded' if w<d else 'counterexample'),(trial,d,mode,w,result)
    if result['support']:
     v=sum(1<<q for q in result['support']);assert v in logical and bin(v).count("1")<=w
print('PASS: 80 random small CSS inputs; unpruned/counting/stabilizer modes agree with complete enumeration')
