# BB784 concrete sparse input bridge

The committed matrix input (SHA256 1ff61cfbf9bb8ff31770c374c2547a60857003955992c8a9561c314756ccc176) is the same one used by the recorded root diagnostics and depth-six sampling. `prepare_bb784_input.py` regenerates the concrete arrays; regeneration was checked byte-for-byte. Python is not a proof source.

Lean checks table consistency and pointwise equality of decoded checks to BB784_Z and stabilizers to BB784_X. The input's x-sector label denotes X-type logical operators, whose check matrix is H_Z. The matrix correspondence does not require an additional coordinate permutation. A conditional theorem transports sharedRoots acceptance to the existing certificate over these BB784 matrices.

Trust: three finite facts use native_decide. build.log prints their exact generated native axiom dependencies. The certificate bridge depends on the two correspondence facts, not on a newly assumed equality. Generic checker proofs remain unchanged. This is compiled-evaluation trust, not a pure-kernel evaluation claim.

Tests flip one bit while leaving cached tables unchanged (rejected), show the flipped row differs from BB784_Z, and show the check row is not BB784_X. All passed. The initial attempt to equate checks to X and stabilizers to Z was rejected by native_decide; correcting the logical-sector interpretation matched the existing exporter.

Not proved here: reducer basis membership, 736-root coverage, worker acceptance, or any distance lower bound. No new search/benchmark run was performed.

Reproduce from repository root: `python3 scripts/growth/prepare_bb784_input.py`. Compile the new module, then BB784SparseInputTests.lean with the repository Lean4.30 Lake environment. When reusing ../Lean-QEC-distance dependencies, cd there before running lake; pass --root=<absolute-growth-tree> when writing the input module olean into its .lake/build/lib/lean/LeanQEC/Stabilizer/Examples/BB directory.
