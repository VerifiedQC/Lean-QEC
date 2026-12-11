import LeanQEC.ComputerAlgebra.BitVecCorrectness

/-- Decode the flattened representation without changing matrix entries. -/
lemma BitVecMatrix_flatten_matrix {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) (ZMod 2)) :
    BitVecMatrix (flatten_matrix M) = M := by
  ext i j
  simp only [BitVecMatrix, flatten_matrix_get]
  generalize M i j = a
  fin_cases a <;> decide

/-- An explicit right inverse certifies full row rank. -/
lemma Matrix.rank_ge_of_right_inverse {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) (ZMod 2))
    (R : Matrix (Fin n) (Fin r) (ZMod 2)) (h : M * R = 1) :
    r ≤ M.rank := by
  have hr := Matrix.rank_mul_le_left M R
  simpa only [h, Matrix.rank_one, Fintype.card_fin] using hr
