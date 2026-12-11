# Verified BB784 reducer membership

GrowthSearchReducerCertificate checks each reducer row against an explicit XOR
of supplied stabilizer rows and proves membership in their row space. The
generic proof uses only propext, Classical.choice and Quot.sound. Duplicate
indices, zero rows and unhelpful pivots are allowed; they cannot invalidate
membership. Neither echelon completeness nor independence is assumed.

BB784SparseBasis contains 380 entries generated with tracked XOR combinations.
The basis literal is taken from evaluate_sparse.generate on the already
verified matrix input, and is definitionally equal (rfl) to the projection of
the certificates. The Python generator is untrusted; Lean checks every XOR
equation. basis_mem_rowSpace uses one new native_decide fact plus the previously
checked BB784SparseInput.stabs_eq_X. Exact closures are in concrete.log.
This proves membership, not rank 380, k=24 or a distance bound.

Generic tests accept a sum, reject an incorrect row, and accept cancellations
and an unhelpful pivot. Concrete tests check 380 entries and reject a one-bit
change to the first row. All pass. No new search or performance run.

Regenerate: python3 scripts/growth/prepare_bb784_basis.py. Compile generic
certificate module and its tests, then the concrete basis module and its tests
using Lean4.30.0. Use the same growth-root/distance-dependency arrangement as
verified-static-input/README.md when reusing local dependencies. The concrete
module raises elaboration recursion/heartbeat limits for its long literal
certificate lists; default recursion depth rejected them.

Formal workers should import BB784SparseInput.tables and BB784SparseBasis.basis
directly. Existing diagnostic executables still use their own generated data.
Root coverage and full accepted search facts remain outstanding.
