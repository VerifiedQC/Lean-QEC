import LeanQEC.Stabilizer.BB
import LeanQEC.Stabilizer.GrowthSearchCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ReferenceFeasibility
-- Fixed roots and rules: singletonCertificate, budget d-1, fuel d.
def A := BB3_matrix 12 6 (true, 3) (false, 1) (false, 2)
def B := BB3_matrix 12 6 (false, 3) (true, 1) (true, 2)
def H := A.hstack_fin B
def S := B.transpose.hstack_fin A.transpose
theorem evaluated : GrowthSearchCertificate.singletonCertificate H S 11 11 = true := by
  native_decide
end ReferenceFeasibility
#print axioms ReferenceFeasibility.evaluated
