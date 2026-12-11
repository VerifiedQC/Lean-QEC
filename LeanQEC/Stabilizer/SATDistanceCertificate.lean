import LeanQEC.Stabilizer.DistanceCertificate
import LeanQEC.Stabilizer.BitVecSATToDist

namespace DistanceCertificate

/-- Adapter from the existing SAT certificate backend to the common sector contract.
A future structure-aware checker can satisfy the same contract independently. -/
theorem sat_sector_lower_bound
    {n r s k : ℕ} [NeZero n] [NeZero r] [NeZero k] [NeZero (n - s)]
    {checks : Matrix (Fin r) (Fin n) (ZMod 2)}
    {stabilizers : Matrix (Fin s) (Fin n) (ZMod 2)}
    (ker : Matrix (Fin k) (Fin n) (ZMod 2))
    (hker : ker.is_ker_for stabilizers) {d : ℕ} (hd : d ≤ n)
    (cert : lt_dist_sat (flatten_matrix checks) (flatten_matrix ker)
      (d - 1) (Nat.clog 2 n)) :
    SectorLowerBound checks stabilizers d := by
  intro x hx hn
  exact le_trans (lt_dist_sat_sound ker hker hd cert) (sector_distance_le hx hn)

end DistanceCertificate
