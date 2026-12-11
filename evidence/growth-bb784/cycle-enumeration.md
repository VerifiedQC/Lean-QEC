# Verified finite cycle enumeration

`BB784CycleEnumeration.covers_small_support` proves that every nonzero BB784_Z
kernel vector with support cardinality below 30 contains the bits of a trace
returned by `cyclesAt q` for some start q. The returned trace has 3–7 bits.
No coverage or pruning assumption remains in this theorem.

## Algorithm and proof

A trace stores its start, current endpoint, visited bits, and used checks.
Children choose a check incident to the endpoint and then a bit incident to that
check. Repeated checks and bits are rejected. At most six extensions are made.
A trace is returned as a cycle only when it has at least three bits and a fresh
check connects its endpoint to its start.

`cycle_mem` proves that all prefixes of an indexed incidence cycle occur in this
finite search, provided its prefixes pass the supplied guard and the adjacency
lists contain the actual incidences. This theorem needs no assumptions about
list ordering or uniqueness.

The concrete sparse guard examines only checks incident to the new endpoint.
It rejects a connection to a strict interior bit other than the immediate
predecessor; the start is exempt so that the cycle may close. `sparseGuard_iff`
proves equivalence to this semantic condition. The prior shortest-cycle
restrictions imply that two distinct cycle bits sharing any check are consecutive,
so every prefix of the selected shortest cycle passes the guard.

The BB784 instance uses the checked sparse tables and the previously proved
chordless cycle contained in the given support. It does not incorrectly assume
that a shortest cycle within a support is shortest in the entire matrix graph.
Instead, it transports the two actual incidence restrictions into the enumeration.

This enumerator continues expanding even if a prefix can already close, whereas
the diagnostic C++ can stop at that prefix. Its output can therefore be a
superfamily; no equality of output lists or node counts is claimed. Future root
matching only needs a transformed raw root contained in each returned bit set.

## Remaining obligations

- Reduce arbitrary starts to the two block basepoints by the proved symmetries.
- Check a raw-root/transformation witness for each enumerated output, using the
  established pullback coordinate direction.
- Complete all 730 filtered-root search acceptance obligations.

Thus RawCovers23 and the BB784 distance lower bound remain unproved. No concrete
BB784 enumeration was evaluated in this checkpoint; there is no new finite native
fact. Generic completeness/pruning proofs use only the standard three axioms.
The BB784 theorem inherits only sparse_geometry, rows_eq_Z, and tables_checked.

## Reproduction

```sh
lake build LeanQEC.Stabilizer.GrowthSearchCycleEnumerationTests LeanQEC.Stabilizer.Examples.BB.BB784CycleEnumeration
```

Use the pinned Lean 4.30.0 toolchain. Tests check both triangle orientations,
insufficient fuel, a rejecting guard, a false triangle sharing a single check,
strict-interior pruning, and preservation of the closing edge to the start.
Raw compiler/axiom output is in verified-cycle-enumeration.log.
