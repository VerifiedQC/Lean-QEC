# Conditional concrete sparse-checker assembly

`BB784SparseCertificate.lean` compiles with Lean 4.30.0. It proves the missing
stabilizer-to-kernel premise directly from `BB784_orth`, then instantiates the
root-certificate soundness theorem with the verified static tables and reducer.

`sector_lower_bound` retains two explicit hypotheses: coverage and full Boolean
acceptance for the same supplied root list. `distance_eq_24` specializes these to
23 and uses the existing sector symmetry, parity, and upper witness. Neither
hypothesis has been proved for the diagnostic 736-root family. This is **not**
a completed BB784 lower-bound or exact-distance proof.

No new `native_decide` invocation is introduced. The complete inherited axiom
closures are in `build.log`: orthogonality brings the existing native dot-product
facts; the sector theorem additionally uses the reducer certificate and matrix
correspondences; exact distance additionally uses the existing symmetry, parity,
and upper-witness dependencies. `tables_checked` is not in these closures.

Rebuild in a checkout containing the preceding modules with Lean 4.30.0:

```sh
lake build LeanQEC.Stabilizer.Examples.BB.BB784SparseCertificate
```

The recorded build used the existing dependency cache in Lean-QEC-distance and
compiled the growth worktree source with an explicit `--root` and output olean.
No search or timing run was performed for this change.
