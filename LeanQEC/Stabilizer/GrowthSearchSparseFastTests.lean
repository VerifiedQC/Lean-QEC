import LeanQEC.Stabilizer.GrowthSearchSparseFast
import LeanQEC.Stabilizer.GrowthSearchSparseSplitTests
namespace GrowthSearchSparse.SplitTests
example : fastSplitWorker tables basis 2 1 sampleJob 2 sampleOwner 0 100 = true := by decide
example : fastSplitWorker tables basis 2 1 sampleJob 2 sampleOwner 1 100 = true := by decide
example : fastSplitWorker tables basis 2 1 sampleJob 2 sampleOwner 0 0 = false := by decide
example : fastSplitWorker tables basis 3 4 (3, rootState tables 7 0 0)
    1 (fun _ => 0) 0 100 = false := by decide
example : fastSplitWorker tables basis 3 4 (3, rootState tables 85 0 0)
    1 (fun _ => 0) 0 100 = true := by decide
end GrowthSearchSparse.SplitTests
