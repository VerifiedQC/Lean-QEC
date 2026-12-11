"""Generate a fixed 30-vertex tree and short-route witnesses, checked by Lean decide.
No quantum-code input or exclusion search is involved.
"""
from collections import deque
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
adj = [set() for _ in range(30)]
adj[0].add(1); adj[1].add(0)
for j in range(2, 30):
    p = (j-2)//2
    adj[j].add(p); adj[p].add(j)
routes = []
for u in range(30):
    for v in range(30):
        queue = deque([[u]])
        while queue:
            path = queue.popleft()
            if path[-1] == v:
                routes.append(path); break
            queue.extend(path+[w] for w in sorted(adj[path[-1]]) if w not in path)
assert max(map(len, routes)) == 8
lst = lambda xs: '['+','.join(map(str,xs))+']'
source = '''import LeanQEC.Stabilizer.GrowthSearchShortWalk
import Mathlib.Data.Fin.VecNotation

/-! A fixed two-sided depth-three binary tree. All finite route checks use
kernel `decide`, not native_decide. The Python generator is untrusted. -/
namespace GrowthSearchMooreTree
open SimpleGraph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''
source += 'def neighbors : Fin 30 → List (Fin 30) := !['+','.join(lst(sorted(s)) for s in adj)+']\n'
source += '''theorem neighbors_nodup : ∀ u, (neighbors u).Nodup := by decide

def tree : SimpleGraph (Fin 30) where
  Adj u v := v ∈ neighbors u
  symm := by change ∀ u v, v ∈ neighbors u → u ∈ neighbors v; decide
  loopless := ⟨by decide⟩
instance : DecidableRel tree.Adj := fun _ _ => by dsimp [tree]; infer_instance
'''
source += 'def routes : Array (List (Fin 30)) := #[\n'+',\n'.join(map(lst,routes))+']\n'
source += '''def route (u v : Fin 30) : List (Fin 30) := routes[u.val*30+v.val]!

theorem route_checked : ∀ u v,
    (route u v).head? = some u ∧ (route u v).getLast? = some v ∧
    (route u v).Nodup ∧ (route u v).IsChain tree.Adj ∧ (route u v).length ≤ 8 := by decide

theorem short_paths (u v : Fin 30) : ∃ p : tree.Walk u v, p.IsPath ∧ p.length ≤ 7 := by
  obtain ⟨hh, ht, hn, hc, hl⟩ := route_checked u v
  have hne : route u v ≠ [] := by intro he; simp [he] at hh
  have heada : (route u v).head hne = u := by
    rw [List.head?_eq_some_head hne] at hh
    exact Option.some.inj hh
  have lasta : (route u v).getLast hne = v := by
    rw [List.getLast?_eq_some_getLast hne] at ht
    exact Option.some.inj ht
  let p := (Walk.ofSupport (route u v) hne hc).copy heada lasta
  refine ⟨p, ?_, ?_⟩
  · apply Walk.IsPath.mk'
    simpa [p] using hn
  · simpa [p, Walk.length_ofSupport] using (show (route u v).length - 1 ≤ 7 by omega)

/-- Depth-three branching from the two ends of one edge. -/
def treeMap {V : Type*} (a b : V) (branch : V → V → Fin 2 → V) : Fin 30 → V :=
  let v0 := a
  let v1 := b
'''
for j in range(2,30):
    p = (j-2)//2
    prev = 1-p if p<2 else (p-2)//2
    source += f'  let v{j} := branch v{p} v{prev} {j%2}\n'
source += '  !['+','.join('v'+str(i) for i in range(30))+']\n'
source += '''
theorem map_neighbors {V : Type*} (G : SimpleGraph V) (a b : V) (hab : G.Adj a b)
    (branch : V → V → Fin 2 → V) (ha : ∀ v prev i, G.Adj v (branch v prev i)) :
    ∀ u, (neighbors u).Forall (fun v => G.Adj (treeMap a b branch u) (treeMap a b branch v)) := by
  have hb : ∀ v prev i, G.Adj (branch v prev i) v := fun v prev i => (ha v prev i).symm
  intro u
  fin_cases u <;> simp [neighbors, treeMap, hab, hab.symm, ha, hb]

theorem map_neighbors_nodup {V : Type*} (a b : V) (branch : V → V → Fin 2 → V)
    (hn : ∀ v prev i, branch v prev i ≠ prev)
    (hd : ∀ v prev, branch v prev 0 ≠ branch v prev 1) :
    ∀ u, ((neighbors u).map (treeMap a b branch)).Nodup := by
  have hn' : ∀ v prev i, prev ≠ branch v prev i := fun v prev i => (hn v prev i).symm
  intro u
  fin_cases u <;> simp [neighbors, treeMap, hn, hn', hd]

end GrowthSearchMooreTree
#print axioms GrowthSearchMooreTree.short_paths
#print axioms GrowthSearchMooreTree.map_neighbors
#print axioms GrowthSearchMooreTree.map_neighbors_nodup
'''
(ROOT/'LeanQEC/Stabilizer/GrowthSearchMooreTree.lean').write_text(source)
print('Generated 30 vertices, 29 edges, 900 kernel-checkable routes')
