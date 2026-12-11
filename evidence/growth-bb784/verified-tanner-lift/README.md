# Paired-cycle to bipartite-cycle bridge

GrowthSearchTannerWalk defines the bit/check bipartite graph, chooses the check
label witnessing each paired edge, and lifts each paired edge to two incidence
edges. The lifted walk has exactly twice the original length.

The substantive lemma is incidence_mem_lift: an incidence edge determines the
original paired edge, using the check-local involution. Consequently a paired
trail lifts to a trail even when check vertices repeat. For a paired cycle, the
lift is a nonempty closed trail; Mathlib's cycleBypass extracts an actual
bipartite cycle, with length at most twice the paired-cycle length.

This avoids a bespoke repeated-check shortening induction. It uses neither
LinearIncidence nor cubicity: the pairing itself prevents incidence edges from
repeating. Those stronger hypotheses remain necessary elsewhere in coverage.
Both audited theorem closures use only the standard three axioms. No native
computation, new search, or performance run is used.

Tests build a six-bit cycle with one check pairing both 0↔1 and 3↔4. The complete
incidence structure is linear, but the lifted walk repeats that check vertex.
The general theorem still provides a genuine bipartite cycle of length at most
12; a concrete six-edge (three-bit) cycle in the same incidence graph separately
witnesses the available shortening. All tests use kernel decide/proofs.

Lean 4.30.0 module and tests both compile with exit 0. Reproduce:

```sh
lake build LeanQEC.Stabilizer.GrowthSearchTannerWalkTests
```

Recorded build used the Lean-QEC-distance cache with explicit --root and output
paths for Lean-QEC-growth. Existing files/theorems remain unchanged.

Remaining work: derive a paired cycle of length <=7 using the cubic Moore bound;
convert the resulting bipartite cycle into the indexed IncidenceCycle interface
with half-length and the >=3-bit bound; choose a shortest such cycle and establish
the stronger no-extra-check chord condition used by cycle_dfs; prove finite orbit
enumeration completeness; establish full acceptance. This bridge alone does not
prove RawCovers or any BB784 distance lower bound.
