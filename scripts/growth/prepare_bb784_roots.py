"""Materialize the archived BB784 cycle roots; no coverage or search is run.

The raw C++ canonicalizer uses translation AND y reflection. Its enumeration is
untrusted. Lean checks all syndromes and filters half-overlap-invalid roots.
"""
import hashlib
import json
from pathlib import Path
from prepare_bb784_input import write_data

ROOT = Path(__file__).resolve().parents[2]
BASE = ROOT / 'evidence/growth-bb784/native-bb784'
cycles_path = BASE / 'cycle-export/cycles.json'
matrix_path = BASE / 'matrix.txt'
cycles = json.loads(cycles_path.read_text())
lines = matrix_path.read_text().splitlines()
n, r, t = map(int, lines[0].split())
assert (n, r, t) == (784, 392, 392)
rows = [set(map(int, line.split()[1:])) for line in lines[1:1+r]]
stabs = [set(map(int, line.split()[1:])) for line in lines[1+r:]]
entries, kept, removed = [], [], []
for index, qs in enumerate(cycles):
    assert qs and len(set(qs)) == len(qs) and all(0 <= q < n for q in qs)
    chosen = sum(1 << q for q in qs)
    syndrome = sum((len(set(qs) & row) % 2) << i for i, row in enumerate(rows))
    entries.append(f'⟨{chosen},0,{syndrome}⟩')
    (kept if all(2 * len(set(qs) & s) <= len(s) for s in stabs) else removed).append(index)
assert len(cycles) == 736 and len(kept) == 730
raw = write_data()
assert raw == ',\n'.join(entries)
output = '''import LeanQEC.Stabilizer.Examples.BB.BB784Data
import LeanQEC.Stabilizer.Examples.BB.BB784SparseInput
import LeanQEC.Stabilizer.GrowthSearchRootFilter

/-! Untrusted archived cycle representatives, with checked syndromes and a proved
safe filtering operation. No completeness claim about enumeration is made. -/
namespace BB784CycleRoots
open GrowthSearchSparse GrowthSearchMask
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def valid (a : Root 784 392) : Bool :=
  rootCheck BB784SparseInput.tables a.chosen a.forbidden a.syndrome

def roots : List (Root 784 392) := raw.filter valid

/-- Original zero-based indices are retained, so worker indices cannot silently
be confused with positions in the filtered list. -/
def keptIndices : List Nat := (raw.zipIdx.filter (fun p => valid p.1)).map Prod.snd

theorem checked_data : raw.length = 736 ∧ roots.length = 730 ∧
    raw.all (fun a => decide (∀ i,
      a.syndrome.getLsbD i.val = oddOverlap (BB784SparseInput.tables.rows i) a.chosen)) = true ∧
    keptIndices = ''' + '[' + ','.join(map(str, kept)) + '''] := by
  native_decide

theorem syndromes : ∀ a ∈ raw, ∀ i,
    a.syndrome.getLsbD i.val = oddOverlap (BB784SparseInput.tables.rows i) a.chosen := by
  intro a ha
  exact of_decide_eq_true (List.all_eq_true.mp checked_data.2.2.1 a ha)

theorem roots_valid : ∀ a ∈ roots, valid a = true := by
  intro a ha
  exact (List.mem_filter.mp ha).2

end BB784CycleRoots
#print axioms BB784CycleRoots.syndromes
#print axioms BB784CycleRoots.roots_valid
'''
(ROOT / 'LeanQEC/Stabilizer/Examples/BB/BB784CycleRoots.lean').write_text(output)
receipt = dict(raw_count=len(cycles), filtered_count=len(kept),
               removed_original_indices=removed, filtered_to_original=kept,
               cycle_sha256=hashlib.sha256(cycles_path.read_bytes()).hexdigest(),
               matrix_sha256=hashlib.sha256(matrix_path.read_bytes()).hexdigest(),
               coverage_proved=False, canonicalizer='translation and y reflection')
folder = ROOT / 'evidence/growth-bb784/verified-cycle-roots'
folder.mkdir(exist_ok=True)
(folder/'mapping.json').write_text(json.dumps(receipt, indent=2)+'\n')
print(f'Generated {len(cycles)} raw roots; {len(kept)} retained; removed {removed}')
