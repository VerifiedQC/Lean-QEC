"""Rebuild BB matrices and check translation assumptions before search input export."""
import argparse
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('n',type=int,choices=[72,144,784]);p.add_argument('sector',choices=['x','z']);p.add_argument('output');a=p.parse_args()
l,m=(6,6) if a.n==72 else (12,6) if a.n==144 else (28,14)
A=[(3,0),(0,1),(0,2)] if a.n!=784 else [(26,0),(0,6),(0,8)]
B=[(0,3),(1,0),(2,0)] if a.n!=784 else [(0,7),(9,0),(20,0)]
h=l*m

def mat(terms,sign=1):
 return [{((i//m+sign*x)%l)*m+(i%m+sign*y)%m for x,y in terms} for i in range(h)]
def join(x,y):return [s|{h+q for q in t} for s,t in zip(x,y)]
x=join(mat(A),mat(B));z=join(mat(B,-1),mat(A,-1))
assert all(len(s&t)%2==0 for s in x for t in z)
for rows in [x,z]:
 expected={frozenset(s) for s in rows}
 for dx,dy in [(1,0),(0,1)]:
  def shift(q):return (q//h)*h+((q%h//m+dx)%l)*m+(q%m+dy)%m
  assert {frozenset(shift(q) for q in s) for s in rows}==expected
checks,stabs=(z,x) if a.sector=='x' else (x,z)
Path(a.output).write_text(f'{2*h} {h} {h}\n'+''.join(str(len(s))+' '+' '.join(map(str,sorted(s)))+'\n' for s in checks+stabs))
print('matrix',a.n,a.sector,'column weights',sorted({sum(q in s for s in checks) for q in range(2*h)}),'max pairwise row overlap',max(len(s&t) for i,s in enumerate(checks) for t in checks[i+1:]))
