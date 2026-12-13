Run from this directory with Python 3:

    bb=../../../LeanQEC/Stabilizer/Examples/BB
    python3 gen.py "$bb/BB784SparseInput.lean"
    cmp BB784Dimension.lean "$bb/BB784Dimension.lean"

The generator eliminates rows over GF(2). Lean checks the certificates on
the actual Z matrix, then transfers the rank by the X/Z permutations.
The four concrete checks use native_decide. The rank calculation is
independent of the distance search.
