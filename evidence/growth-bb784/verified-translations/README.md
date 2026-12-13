# Concrete translations and conditional orbit assembly

Lean 4.30.0 compilation passed for SectorEquivalence, BB784Translation,
and BB784OrbitCertificate. Existing theorem statements are unchanged.

- SectorEquivalence extends the coordinate transport interface to arbitrary
  equivalences. Weight and kernel transport use only the standard three axioms.
- BB784Translation defines one-step row/column shifts by transporting addition
  in Fin 28 and Fin 14 through the existing product and two-block coordinates.
  x_rows and y_rows each check both X and Z simultaneous row/column identities.
  These are the only two new native_decide facts in the implementation.
- Kernel preservation and stabilizer membership reflection for both generators
  follow from those identities. Iteration proves these properties for every
  choice in Fin 28 × Fin 14, without 392 separate finite matrix checks. Weight
  preservation is algebraic and depends only on the standard three axioms.
- BB784OrbitCertificate supplies a new conditional sector lower bound and exact
  distance theorem. Coverage must hold after one of the verified translations,
  and full acceptance must concern exactly the same roots and distance. The old
  BB784SparseCertificate interface remains intact.

Full axiom closures are retained in generic.log, translation.log and assembly.log.
The final conditional theorem additionally inherits the earlier matrix, reducer,
parity, symmetry, upper-witness, and Boolean-dot-product native dependencies;
it is not a kernel-only certificate.

Tests exercise a genuinely non-involutive three-cycle, reject a column shift
with no matching row shift, check both coordinate wraparounds and both blocks,
check the 28/14 generator periods, and reject accidental cross-block wraparound.

Reproduce from a Lean 4.30.0 checkout:

```sh
lake build LeanQEC.Stabilizer.SectorEquivalenceTests \
  LeanQEC.Stabilizer.Examples.BB.BB784TranslationTests \
  LeanQEC.Stabilizer.Examples.BB.BB784OrbitCertificate
```

Recorded compilation reused the Lean-QEC-distance dependency cache with the
working directory set there (so elan selects 4.30.0), explicit --root pointing
at Lean-QEC-growth, and outputs placed in the cache's module tree. No new search
or performance run was launched. The already running root-0 diagnostic is
separate and does not discharge a formal acceptance premise.

Still missing: a proof that the concrete short-cycle/orbit root family covers
all minimum logical supports, and formal complete checker acceptance. This
checkpoint does not prove the BB784 distance lower bound.
