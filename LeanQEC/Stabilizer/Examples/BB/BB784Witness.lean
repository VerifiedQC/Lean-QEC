import LeanQEC.Stabilizer.BB
import LeanQEC.Stabilizer.DistanceCertificate
import LeanQEC.ComputerAlgebra.BitVecCorrectness

/-! BB784 from Bravyi et al., l=28, m=14,
A=x^26+y^6+y^8, B=y^7+x^9+x^20.
The weight-24 witness gives the upper bound. BB784Distance.lean proves exact distance.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000

def BB784_A := BB3_matrix 28 14 (true, 26) (false, 6) (false, 8)
def BB784_B := BB3_matrix 28 14 (false, 7) (true, 9) (true, 20)
def BB784_X := BB784_A.hstack_fin BB784_B
def BB784_Z := BB784_B.transpose.hstack_fin BB784_A.transpose

def BB784_logical : Fin 784 → ZMod 2 :=
  BitVec_to_vec (0x10200001000008000000810200080020000002000810000001020000100000800000081020008002000000200081000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : BitVec 784)
def BB784_dual : Fin 784 → ZMod 2 :=
  BitVec_to_vec (0x41ee01b2200000000001141c651b22828aac1285114101dc0778356ab6ab04a14c78ca14828bb80ab05b5501dc0778357bf76d55136 : BitVec 784)

def BB784_upper_witness : DistanceCertificate.SectorWitness BB784_X BB784_Z 24 where
  logical := BB784_logical
  dual := BB784_dual
  syndrome_zero := by native_decide
  dual_syndrome_zero := by native_decide
  pairing_one := by native_decide
  weight_eq := by native_decide

theorem BB784_sector_distance_le_24 :
    min_weight_ker_not_mem_rowspace BB784_X BB784_Z ≤ 24 :=
  BB784_upper_witness.upper_bound

#print axioms BB784_sector_distance_le_24

lemma BB784_orth : BB784_X.mutually_orth_rows BB784_Z := by
  rw [← mutually_orth_nat_correct]
  unfold bitvec_mutually_orth_nat
  native_decide

def BB784_css : CSS_pair 784 392 392 :=
  CSS_pair.of_matrices BB784_X BB784_Z BB784_orth

theorem BB784_distance_le_24 : BB784_css.toBSM.distance (by norm_num) ≤ 24 := by
  rw [CSS.toBSM_dist_eq]
  exact le_trans (min_le_right _ _) BB784_upper_witness.upper_bound

#print axioms BB784_distance_le_24
