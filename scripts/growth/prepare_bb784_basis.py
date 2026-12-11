"""Generate untrusted XOR witnesses for the existing BB784 reducer rows."""
from pathlib import Path
from evaluate_sparse import generate

ROOT = Path(__file__).resolve().parents[2]
MATRIX = ROOT / 'evidence/growth-bb784/native-bb784/matrix.txt'
lines = MATRIX.read_text().splitlines()
n, r, t = map(int, lines[0].split())
assert (n, r, t) == (784, 392, 392)
stabs = [sum(1 << q for q in map(int, line.split()[1:])) for line in lines[1+r:]]
reduced = {}
for i, row in enumerate(stabs):
    witness = 1 << i
    while row:
        pivot = row.bit_length()-1
        if pivot in reduced:
            old, combination = reduced[pivot]
            row ^= old
            witness ^= combination
        else:
            reduced[pivot] = row, witness
            break
entries = []
for pivot, (row, witness) in sorted(reduced.items(), reverse=True):
    indices = [i for i in range(t) if witness >> i & 1]
    check = 0
    for i in indices:
        check ^= stabs[i]
    assert check == row
    entries.append(f'⟨{pivot},{row},[' + ','.join(map(str, indices)) + ']⟩')
source, _ = generate(MATRIX, 23)
basis_line = next(line for line in source.splitlines() if line.startswith('def basis :'))
output = '''import LeanQEC.Stabilizer.Examples.BB.BB784SparseInput
import LeanQEC.Stabilizer.GrowthSearchReducerCertificate

/-! Explicit XOR witnesses for each row of the diagnostic reducer. The generator
is untrusted; only the checked XOR equations justify row-space membership.
This does not prove root coverage or search acceptance. -/
open GrowthSearchMask GrowthSearchPacked GrowthSearchReducerCertificate
namespace BB784SparseBasis
set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''
output += 'def entries : List (Entry 784 392) := [' + ','.join(entries) + ']\n'
output += basis_line + '\n'
output += '''
theorem basis_eq_entries : basis = GrowthSearchReducerCertificate.basis entries := by
  rfl

theorem entries_checked : check BB784SparseInput.tables.stabs entries = true := by
  set_option maxRecDepth 100000 in
    set_option maxHeartbeats 0 in
      native_decide

theorem basis_mem_rowSpace : ∀ b ∈ reducerVectors basis, b.2 ∈ BB784_X.rowSpace := by
  rw [basis_eq_entries]
  have h := GrowthSearchReducerCertificate.basis_mem BB784SparseInput.tables.stabs
    entries entries_checked
  simpa only [BB784SparseInput.stabs_eq_X] using h

end BB784SparseBasis
#print axioms BB784SparseBasis.basis_eq_entries
#print axioms BB784SparseBasis.basis_mem_rowSpace
'''
(ROOT / 'LeanQEC/Stabilizer/Examples/BB/BB784SparseBasis.lean').write_text(output)
print(f'Generated {len(entries)} reducer entries with XOR witnesses')
