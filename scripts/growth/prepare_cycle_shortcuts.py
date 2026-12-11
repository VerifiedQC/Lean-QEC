"""Untrusted shortcut witnesses for cycles with 3 through 7 bit vertices."""
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
def find(k,a,b,out):
    adj=[{i,(i+1)%k} for i in range(k)]
    if out: adj.append({a,b})
    else: adj[a].add(b)
    def dfs(bits,checks):
        for c,vs in enumerate(adj):
            if c in checks or bits[-1] not in vs: continue
            if len(bits)>=2 and bits[0] in vs: return bits,checks+[c]
            if len(bits)>=k-1: continue
            for v in sorted(vs):
                if v not in bits:
                    ans=dfs(bits+[v],checks+[c])
                    if ans: return ans
    for v in range(k):
        ans=dfs([v],[])
        if ans: return ans
    raise AssertionError((k,a,b,out))
def data(out):
    rows=[]
    for k in range(8):
        for a in range(8):
            for b in range(8):
                good=3<=k and a<k and b<k and (a!=b if out else b!=a and b!=(a+1)%k)
                bs,cs=find(k,a,b,out) if good else ([],[])
                ar=lambda xs:'#['+','.join(map(str,xs))+']'
                rows.append('⟨'+ar(bs)+', '+ar(cs)+'⟩')
    return '#[\n'+',\n'.join(rows)+']'
s='''import LeanQEC.Stabilizer.GrowthSearchCycleShortcut
namespace GrowthSearchIncidence
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def usedPattern (k a b : Nat) (v c : Fin k) : Prop :=
  v.val = c.val ∨ v.val = (c.val+1)%k ∨ c.val = a ∧ v.val = b

def outsidePattern (k a b : Nat) (v : Fin k) (c : Fin (k+1)) : Prop :=
  (c.val < k ∧ (v.val = c.val ∨ v.val = (c.val+1)%k)) ∨
  (c.val = k ∧ (v.val = a ∨ v.val = b))
instance (k a b) : DecidableRel (usedPattern k a b) := fun _ _ => by unfold usedPattern; infer_instance
instance (k a b) : DecidableRel (outsidePattern k a b) := fun _ _ => by unfold outsidePattern; infer_instance
'''
for name,out in [('used',False),('outside',True)]:
    s+=f'def {name}Data : Array CycleData := '+data(out)+'\n'
    s+=f'def {name}Witness (k a b : Fin 8) : CycleData := {name}Data[k.val*64+a.val*8+b.val]!\n'
    pre='a ≠ b' if out else 'b.val ≠ a.val ∧ b.val ≠ (a.val+1)%k.val'
    r='(k.val+1)' if out else 'k.val'
    s+=f'''theorem {name}_checked : ∀ k a b : Fin 8,
    3 ≤ k.val → a.val < k.val → b.val < k.val → {pre} →
    ({name}Witness k a b).Valid k.val {r} ({name}Pattern k.val a.val b.val) ∧
    ({name}Witness k a b).bits.size < k.val := by decide
'''
s+='end GrowthSearchIncidence\n#print axioms GrowthSearchIncidence.used_checked\n#print axioms GrowthSearchIncidence.outside_checked\n'
(ROOT/'LeanQEC/Stabilizer/GrowthSearchCycleShortcutData.lean').write_text(s)
