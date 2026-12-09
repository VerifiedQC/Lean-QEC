"""BB784 construction and logical-witness search; no distance lower-bound claim."""
import json, random, time
from pathlib import Path
L,M=28,14
N=L*M
A=[(26,0),(0,6),(0,8)]
B=[(0,7),(9,0),(20,0)]
def matrix(terms,transpose=False):
 return [sum(1<<(((i//M+(-a if transpose else a))%L)*M+(i%M+(-b if transpose else b))%M) for a,b in terms) for i in range(N)]
def rref(rows, n):
 rows=rows.copy(); piv=[]; r=0
 for c in range(n):
  j=next((j for j in range(r,len(rows)) if rows[j]>>c&1),None)
  if j is None: continue
  rows[r],rows[j]=rows[j],rows[r]
  for j in range(len(rows)):
   if j!=r and rows[j]>>c&1: rows[j]^=rows[r]
  piv.append(c); r+=1
 return rows[:r],piv
def kernel(rows,n):
 rows,piv=rref(rows,n); free=[c for c in range(n) if c not in piv]
 return [(1<<c)|sum(((row>>c)&1)<<p for row,p in zip(rows,piv)) for c in free]
a,b=matrix(A),matrix(B); at,bt=matrix(A,True),matrix(B,True)
hx=[x|(y<<N) for x,y in zip(a,b)];hz=[x|(y<<N) for x,y in zip(bt,at)]
assert all((x&z).bit_count()%2==0 for x in hx for z in hz)
rx=len(rref(hx,2*N)[0]);rz=len(rref(hz,2*N)[0]);dual=kernel(hz,2*N)
print('n,k,ranks',2*N,2*N-rx-rz,rx,rz,flush=True)
# First exploit single-block kernel vectors; enumerate if this subspace is small.
best=2*N; result={};start=time.time()
for terms,shift in [(a,0),(b,N)]:
 basis=kernel(terms,N);print('block nullity',len(basis),flush=True)
 if len(basis)>24:continue
 v=0;prev=0
 for i in range(1,1<<len(basis)):
  g=i^(i>>1); delta=g^prev;v^=basis[delta.bit_length()-1];prev=g
  w=v.bit_count()
  if w>=best:continue
  logical=v<<shift
  y=next((y for y in dual if (logical&y).bit_count()%2),None)
  if y is None:continue
  assert all((logical&x).bit_count()%2==0 for x in hx)
  best=w;result={'n':2*N,'k':2*N-rx-rz,'rank_x':rx,'rank_z':rz,'weight':w,'logical':hex(logical),'dual':hex(y),'support':[j for j in range(2*N) if logical>>j&1],'construction':{'l':L,'m':M,'A':A,'B':B},'elapsed_seconds':time.time()-start}
  print('found',w,flush=True)
  Path(__file__).with_name('witness.json').write_text(json.dumps(result,indent=2))
print('best',best,flush=True)
rng=random.Random(78424)
basis=kernel(b,N)
for trial in range(20000):
 rows=basis.copy(); cols=list(range(N));rng.shuffle(cols);r=0
 for c in cols:
  j=next((j for j in range(r,len(rows)) if rows[j]>>c&1),None)
  if j is None:continue
  rows[r],rows[j]=rows[j],rows[r]
  for j in range(len(rows)):
   if j!=r and rows[j]>>c&1:rows[j]^=rows[r]
  r+=1
  if r==len(rows):break
 for v in rows:
  w=v.bit_count();logical=v<<N
  if w>=best:continue
  y=next((y for y in dual if (logical&y).bit_count()%2),None)
  if y is None:continue
  assert all((logical&x).bit_count()%2==0 for x in hx)
  best=w;result.update(weight=w,logical=hex(logical),dual=hex(y),support=[j for j in range(2*N) if logical>>j&1],trial=trial,elapsed_seconds=time.time()-start)
  Path(__file__).with_name('witness.json').write_text(json.dumps(result,indent=2));print('random found',w,trial,flush=True)
 if best<=24:break
print('final',best,flush=True)
