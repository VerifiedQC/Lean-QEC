import LeanQEC.Stabilizer.Examples.BB.BB72
import LeanQEC.Stabilizer.SATDistanceCertificate

/-! Exact distance, with an explicit logical operator and a dual witness.
These concrete computations establish the upper bound independently of the
kernel-basis rank certificates used by the SAT lower bound.
-/

open DistanceCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def BB72_logical : Fin 72 → ZMod 2 :=
  BitVec_to_vec (0x120920800000000000 : BitVec 72)

def BB72_logical_dual : Fin 72 → ZMod 2 :=
  BitVec_to_vec (0x8850000229f3 : BitVec 72)

def BB72_upper_witness : SectorWitness BB72_css.H₁ BB72_css.H₂ 6 where
  logical := BB72_logical
  dual := BB72_logical_dual
  syndrome_zero := by native_decide
  dual_syndrome_zero := by native_decide
  pairing_one := by native_decide
  weight_eq := by native_decide

/-- Regression of the common lower-bound interface against both SAT certificates. -/
theorem BB72_certified_lower : 6 ≤ BB72_css.toBSM.distance (by norm_num) := by
  apply css_lower_bound BB72_css (by norm_num)
  · apply sat_sector_lower_bound BB72_Z_ker_mat BB72_Z_ker_is_ker (by norm_num)
    simpa [BB72_css, CSS_pair.of_matrices, ← BB72_X_correct,
      BB72_Z_ker_mat_correct] using BB72_dist_z
  · apply sat_sector_lower_bound BB72_X_ker_mat BB72_X_ker_is_ker (by norm_num)
    simpa [BB72_css, CSS_pair.of_matrices, ← BB72_Z_correct,
      BB72_X_ker_mat_correct] using BB72_dist_x

theorem BB72_distance_exact : BB72_css.toBSM.distance (by norm_num) = 6 :=
  css_exact_of_z_witness BB72_css BB72_certified_lower BB72_upper_witness

/-- The same exact distance for the corresponding quantum stabilizer code. -/
theorem BB72_stabilizer_distance_exact : BB72_css.toStabCode.distance = 6 :=
  css_stabilizer_exact BB72_css BB72_distance_exact
