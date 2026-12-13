import LeanQEC.Stabilizer.GrowthSearchPacked

/-! Certificates for reducer rows. Each entry supplies a list of stabilizer rows
whose XOR is checked. Pivot order, distinctness and spanning completeness are not
assumptions: they are irrelevant to this one-sided row-space membership check. -/
namespace GrowthSearchReducerCertificate
open GrowthSearchMask GrowthSearchPacked
variable {n r : Nat}

structure Entry (n r : Nat) where
  pivot : Fin n
  row : BitVec n
  combination : List (Fin r)

def combine (rows : Fin r → BitVec n) : List (Fin r) → BitVec n
  | [] => 0
  | i :: rest => rows i ^^^ combine rows rest

def check (rows : Fin r → BitVec n) (entries : List (Entry n r)) : Bool :=
  entries.all (fun e => decide (combine rows e.combination = e.row))

def basis (entries : List (Entry n r)) : List (Fin n × BitVec n) :=
  entries.map (fun e => (e.pivot, e.row))

theorem combine_mem (rows : Fin r → BitVec n) (indices : List (Fin r)) :
    vector (combine rows indices) ∈ Matrix.rowSpace (fun i => vector (rows i)) := by
  induction indices with
  | nil =>
    have hz : vector (0 : BitVec n) = 0 := by
      funext q
      simp [GrowthSearchMask.vector]
    rw [combine, hz]
    exact (Matrix.rowSpace (fun i => vector (rows i))).zero_mem
  | cons i rest ih =>
    rw [combine, vector_xor]
    exact (Matrix.rowSpace (fun i => vector (rows i))).add_mem
      Matrix.row_mem_rowSpace ih

theorem entry_mem (rows : Fin r → BitVec n) (entries : List (Entry n r))
    (h : check rows entries = true) (e : Entry n r) (he : e ∈ entries) :
    vector e.row ∈ Matrix.rowSpace (fun i => vector (rows i)) := by
  have hc : combine rows e.combination = e.row :=
    of_decide_eq_true (List.all_eq_true.mp h e he)
  rw [← hc]
  exact combine_mem rows e.combination

theorem basis_mem (rows : Fin r → BitVec n) (entries : List (Entry n r))
    (h : check rows entries = true) :
    ∀ b ∈ reducerVectors (basis entries),
      b.2 ∈ Matrix.rowSpace (fun i => vector (rows i)) := by
  intro b hb
  simp only [reducerVectors, basis, List.mem_map] at hb
  obtain ⟨a, ⟨e,he,rfl⟩,rfl⟩ := hb
  exact entry_mem rows entries h e he

end GrowthSearchReducerCertificate
#print axioms GrowthSearchReducerCertificate.basis_mem
