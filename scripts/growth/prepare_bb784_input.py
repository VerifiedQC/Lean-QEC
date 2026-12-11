"""Regenerate BB784 sparse data; Lean checks correspondence, Python is untrusted."""
from pathlib import Path
from evaluate_sparse import generate
ROOT = Path(__file__).resolve().parents[2]
INPUT = ROOT / 'evidence/growth-bb784/native-bb784/matrix.txt'
OUTPUT = ROOT / 'LeanQEC/Stabilizer/Examples/BB/BB784SparseInput.lean'
HEADER = """import LeanQEC.Stabilizer.GrowthSearchSparseShared
import LeanQEC.Stabilizer.Examples.BB.BB784Witness

/-! Concrete BB784 sparse tables. Data are generated from the diagnostic input;
the matrix correspondences below are checked in Lean, not inferred from Python.
Concrete finite checks use native_decide and therefore trust compiled evaluation.
This file proves neither root coverage nor a distance lower bound. -/
open GrowthSearchSparse GrowthSearchMask
namespace BB784SparseInput
"""
TAIL = """
theorem tables_checked : tables.check = true := by
  set_option maxRecDepth 100000 in
    set_option maxHeartbeats 0 in
      native_decide

theorem tables_correct : tables.Correct := tables.check_sound tables_checked

theorem rows_eq_Z : (fun i => vector (tables.rows i)) = BB784_Z := by
  have h : ∀ i q, vector (tables.rows i) q = BB784_Z i q := by
    set_option maxRecDepth 100000 in
      set_option maxHeartbeats 0 in
        native_decide
  exact funext (fun i => funext (h i))

theorem stabs_eq_X : (fun i => vector (tables.stabs i)) = BB784_X := by
  have h : ∀ i q, vector (tables.stabs i) q = BB784_X i q := by
    set_option maxRecDepth 100000 in
      set_option maxHeartbeats 0 in
        native_decide
  exact funext (fun i => funext (h i))

/-- The existing input searches X-type logical operators: checks are H_Z,
while stabilizer rows are H_X. This transfers only the computed root certificate;
root coverage and reducer-row membership remain separate obligations. -/
theorem sharedRoots_certificate (basis : List (Fin 784 × BitVec 784))
    (distance fuel : Nat) (roots : List (Root 784 392))
    (h : sharedRoots tables basis distance fuel roots = true) :
    GrowthSearchCertificate.rootsCertificate BB784_Z BB784_X
      (GrowthSearchPacked.reducerVectors basis) distance fuel
      (roots.map Root.toNode) = true := by
  have hh := GrowthSearchSparse.sharedRoots_certificate tables basis distance fuel roots h
  simpa only [rows_eq_Z, stabs_eq_X] using hh

end BB784SparseInput
#print axioms BB784SparseInput.tables_correct
#print axioms BB784SparseInput.rows_eq_Z
#print axioms BB784SparseInput.stabs_eq_X

#print axioms BB784SparseInput.sharedRoots_certificate
"""
source, _ = generate(INPUT, 23)
body = source.split('namespace SparseDiagnostic\n', 1)[1].split('def basis :', 1)[0]
OUTPUT.write_text(HEADER + body + TAIL)
