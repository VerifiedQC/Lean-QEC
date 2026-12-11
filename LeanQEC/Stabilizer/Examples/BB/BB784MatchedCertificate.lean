import LeanQEC.Stabilizer.Examples.BB.BB784MatchedRoots

/-! Root coverage is now discharged. Acceptance of all 730 filtered roots
remains the explicit premise; this is not a BB784 distance proof yet. -/
namespace BB784MatchedCertificate
open GrowthSearchSparse

theorem rawCovers23 : BB784ComposedCertificate.RawCovers 23 :=
  BB784RootMatching.rawCovers23 BB784MatchedRoots.baseMatches

theorem distance_eq_24 (fuel : Nat)
    (accepted : sharedRoots BB784SparseInput.tables BB784SparseBasis.basis
      23 fuel BB784CycleRoots.roots = true) :
    BB784_css.toBSM.distance (by norm_num) = 24 :=
  BB784RootMatching.distance_eq_24 BB784MatchedRoots.baseMatches fuel accepted
end BB784MatchedCertificate
#print axioms BB784MatchedCertificate.rawCovers23
#print axioms BB784MatchedCertificate.distance_eq_24
