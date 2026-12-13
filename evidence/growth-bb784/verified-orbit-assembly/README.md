# Transported coverage and worker assembly

Lean 4.30.0 compilation passed for both new modules and both test files.
All five new theorem closures contain only propext, Classical.choice, Quot.sound
(see orbit.log and assembly.log). No existing theorem statement is changed.

`GrowthSearchOrbitCertificate` proves that kernel preservation, reflection of
stabilizer membership, and weight preservation suffice to transport a minimum
logical operator. The new soundness theorem needs only coverage of one allowed
transport of each minimum logical operator. No involution, group structure, or
unproved concrete BB784 translation identity is built into it.

`GrowthSearchSparseAssembly` joins batches with the same original fuel, including
empty batches when tables are checked. It also turns acceptance of all workers
for a Lean-computed split frontier into the corresponding checked singleton-root
certificate. Split jobs retain their own computed remaining fuel; this does not
assume fuel monotonicity. Root checks and static table checks remain mandatory.

Tests (all exited 0, no output):
- GrowthSearchOrbitCertificateTests: a three-cycle that is not an involution
  transports a minimum logical operator; the zero map fails weight preservation.
- GrowthSearchSparseAssemblyTests: two workers reassemble a checked root;
  multiple batches including an empty batch join successfully; a positive logical
  root cannot be hidden by batching; malformed tables fail even for zero roots.

Reproduce in a checkout with Lean 4.30.0:

```sh
lake build LeanQEC.Stabilizer.GrowthSearchOrbitCertificateTests \
  LeanQEC.Stabilizer.GrowthSearchSparseAssemblyTests
```

Recorded compilation used the existing Lean-QEC-distance dependency cache,
explicit `--root` pointing at Lean-QEC-growth, and generated module oleans there.
No searches or performance measurements were run. Concrete BB784 translations,
short-cycle/orbit coverage, and complete Boolean acceptance remain outstanding;
these lemmas alone do not establish its distance lower bound.
