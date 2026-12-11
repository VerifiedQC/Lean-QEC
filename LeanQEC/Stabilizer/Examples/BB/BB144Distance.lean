import LeanQEC.Stabilizer.Examples.BB.BB144
import LeanQEC.Stabilizer.SATDistanceCertificate

/-! Exact distance, with an explicit logical operator and a dual witness.
These concrete computations establish the upper bound independently of the
kernel-basis rank certificates used by the SAT lower bound.
-/

open DistanceCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def BB144_logical : Fin 144 → ZMod 2 :=
  BitVec_to_vec (0xc2a8100000000000002b04000 : BitVec 144)

def BB144_logical_dual : Fin 144 → ZMod 2 :=
  BitVec_to_vec (0x2092090002092090 : BitVec 144)

def BB144_upper_witness : SectorWitness BB144_css.H₁ BB144_css.H₂ 12 where
  logical := BB144_logical
  dual := BB144_logical_dual
  syndrome_zero := by native_decide
  dual_syndrome_zero := by native_decide
  pairing_one := by native_decide
  weight_eq := by native_decide

/-- Regression of the common lower-bound interface against both SAT certificates. -/
theorem BB144_certified_lower : 12 ≤ BB144_css.toBSM.distance (by norm_num) := by
  apply css_lower_bound BB144_css (by norm_num)
  · apply sat_sector_lower_bound BB144_Z_ker_mat BB144_Z_ker_is_ker (by norm_num)
    simpa [BB144_css, CSS_pair.of_matrices, ← BB144_X_correct,
      BB144_Z_ker_mat_correct] using BB144_dist_z
  · apply sat_sector_lower_bound BB144_X_ker_mat BB144_X_ker_is_ker (by norm_num)
    simpa [BB144_css, CSS_pair.of_matrices, ← BB144_Z_correct,
      BB144_X_ker_mat_correct] using BB144_dist_x

theorem BB144_distance_exact : BB144_css.toBSM.distance (by norm_num) = 12 :=
  css_exact_of_z_witness BB144_css BB144_certified_lower BB144_upper_witness

/-- The same exact distance for the corresponding quantum stabilizer code. -/
theorem BB144_stabilizer_distance_exact : BB144_css.toStabCode.distance = 12 :=
  css_stabilizer_exact BB144_css BB144_distance_exact
