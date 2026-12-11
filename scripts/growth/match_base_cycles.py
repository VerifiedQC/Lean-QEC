"""Untrusted witness discovery from the exact Lean trace dump; no proof claim."""
import ast, collections, itertools, json, pathlib, re, time
import argparse
parser=argparse.ArgumentParser()
parser.add_argument('directory',type=pathlib.Path,help='directory containing enumeration.log')
P=parser.parse_args().directory.resolve()
R=pathlib.Path(__file__).resolve().parents[2]
raw=json.loads((R/'evidence/growth-bb784/native-bb784/cycle-export/cycles.json').read_text())
source=(R/'LeanQEC/Stabilizer/Examples/BB/BB784CycleRoots.lean').read_text()
masks=[int(x) for x in re.findall(r'⟨(\d+),0,\d+⟩',source)]
assert masks==[sum(1<<b for b in a) for a in raw]
t=time.monotonic(); lookup={}
for idx,a in enumerate(raw):
 for flip in [False,True]:
  for x in range(28):
   for y in range(14):
    key=tuple(sorted(392*(b//392)+14*((b%392//14+x)%28)+(((-b%14 if flip else b%14)+y)%14) for b in a))
    lookup.setdefault(key,(idx,x,y,flip))
print('indexed',len(lookup),'seconds',time.monotonic()-t,flush=True)
stats={}; witnesses=[]; failures=[]
for line in (P/'enumeration.log').read_text().splitlines():
 if not line.startswith('TRACE '):continue
 m=re.fullmatch(r'TRACE (\d+) (\[.*?\]) (\[.*?\])',line);assert m,line
 q=int(m[1]);bits=ast.literal_eval(m[2]);checks=ast.literal_eval(m[3])
 st=stats.setdefault(q,dict(count=0,lengths=collections.Counter(),roots=set()))
 st['count']+=1;st['lengths'][len(bits)]+=1
 witness=next((lookup[s] for k in range(3,len(bits)+1) for s in itertools.combinations(sorted(bits),k) if s in lookup),None)
 if witness is None: failures.append(dict(base=q,bits=bits,checks=checks))
 else:st['roots'].add(witness[0]); witnesses.append([q,bits,list(witness)])
for st in stats.values():st['distinct_raw_roots']=len(st.pop('roots'))
result=dict(stats=stats,unmatched=failures,matched=len(witnesses),diagnostic_only=True)
(P/'matching.json').write_text(json.dumps(result,indent=2)+'\n')
(P/'witnesses.json').write_text(json.dumps(witnesses)+'\n')
print(json.dumps(result,indent=2))
