# Even incidence pairing and the cubic support graph

Lean 4.30.0 compiled four new modules and GrowthSearchIncidenceTests with exit 0.
No search or performance run was launched. Existing theorem statements are
unchanged. This is a prerequisite for coverage, not a short-cycle proof.

- GrowthSearchIncidence proves a finite even type admits a fixed-point-free
  involution (including the empty type). The construction transports the swap of
  Fin 2 through a cardinality equivalence. Each zero-syndrome row meets the vector
  support evenly, so every row incidence set admits such a pairing.
- GrowthSearchPairingGraph builds a loopless symmetric simple graph from these
  check-local pairings. When distinct vertices share at most one check, the map
  from incident checks to neighbors is bijective, proving degree equals incidence
  count. Without this hypothesis, multiple checks can produce the same neighbor.
- GrowthSearchSupportGraph instantiates this construction on the exact subtype
  of supported coordinates. Pairings are mathematical choices; no executable
  pairing or unverified cardinality assertion is trusted.
- BB784Incidence checks the sparse incidence lists have length three and pairwise
  intersections of length at most one. Existing tables_correct and rows_eq_Z
  transport these facts to BB784_Z, proving supportGraph_cubic for every kernel
  vector. There is only one new native fact: sparse_geometry. Its closure also
  includes the already existing tables_checked and rows_eq_Z facts.

All generic theorem closures contain only propext, Classical.choice, Quot.sound.
Full closures are retained in pairing.log, graph.log, support.log and concrete.log.

The separate IncidenceCycle structure requires k >= 3, injective bit vertices,
injective check vertices, and the two incidence edges at each cyclic step. It
is intentionally stronger than an ordinary cycle in the pairing graph. The
C++ exporter also prunes chords and stops at early closure; proving completeness
therefore still requires the shortest-cycle/chordless argument.

Tests (exit 0, no output) cover pairing of empty and six-element sets, rejection
of a one-element pairing, a triangle kernel and its check-distinct incidence
cycle, the degree-two support graph, failure of the linearity premise when two
vertices share three checks, and rejection of repeated check labels.

Reproduce:

```sh
lake build LeanQEC.Stabilizer.GrowthSearchIncidenceTests \
  LeanQEC.Stabilizer.Examples.BB.BB784Incidence
```

Recorded compilation used the Lean-QEC-distance cache from its actual directory
(Lean 4.30.0), explicit --root pointing at Lean-QEC-growth, and cache olean outputs.

Outstanding: the cubic Moore bound (girth >= 8 forces >= 30 vertices), extraction
of a check-distinct incidence cycle from a paired-graph cycle with repeated check
labels, shortest-cycle chordlessness, completeness of the 736 representatives
under translation/reflection, and full acceptance of the 730 filtered roots.
None is asserted by this checkpoint; the BB784 lower bound remains unfinished.
