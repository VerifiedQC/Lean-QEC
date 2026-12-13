# Cubic Moore bound and BB784 short incidence cycle

The generic theorem `GrowthSearchMoore.card_ge_thirty` proves: a nonempty finite
simple graph of minimum degree at least three, with no cycle of length at most
seven, has at least 30 vertices. Its contrapositive supplies an actual cycle.

The proof maps a fixed 30-vertex tree (two depth-three binary trees joined at their
roots) into the graph. At each vertex, two distinct neighbors avoiding the parent
exist by the degree bound. This map is injective on each neighborhood. Any global
collision maps a tree path of length at most seven to a nonempty closed
nonbacktracking walk, from which a short cycle is extracted. In the absence of
such cycles the map is injective, yielding the cardinality bound.

`prepare_moore_tree.py` supplies 900 routes in the fixed tree. Lean kernel `decide`
checks endpoints, no repeated vertices, adjacency and the length bound. The
untrusted generator does not inspect a quantum code or perform exclusion search.
The generic proofs use only propext, Classical.choice, Quot.sound.

`BB784Incidence.exists_short_incidenceCycle` combines this with the previously
proved cubic support graph and Tanner-cycle extraction: every nonzero BB784_Z
kernel vector with support cardinality below 30 contains an incidence cycle with
3–7 bits, distinct bits and distinct checks. It inherits exactly the three prior
native facts sparse_geometry, rows_eq_Z and tables_checked; no new native fact.

This does NOT establish RawCovers23, chordlessness, root enumeration completeness,
full search acceptance, or the BB784 distance lower bound. Shortest-cycle pruning
must still address both a used check touching three chosen bits and an outside
check touching two chosen bits.

## Reproduction

In an ordinary checkout, use the pinned toolchain and run:

```sh
lake build LeanQEC.Stabilizer.GrowthSearchMooreTests LeanQEC.Stabilizer.Examples.BB.BB784ShortCycle
```

With the shared dependency cache, compile in order:

- GrowthSearchShortWalk.lean
- GrowthSearchMooreTree.lean
- GrowthSearchMoore.lean
- GrowthSearchMooreTests.lean
- Examples/BB/BB784ShortCycle.lean

In the shared-cache worktree used for this checkpoint, run from Lean-QEC-distance:

```sh
PATH="$HOME/.elan/bin:$PATH" lake env lean --root=../Lean-QEC-growth \
  -o .lake/build/lib/lean/LeanQEC/Stabilizer/GrowthSearchMoore.olean \
  ../Lean-QEC-growth/LeanQEC/Stabilizer/GrowthSearchMoore.lean
```

Substitute the other module paths in the same command. Dependencies of
BB784Incidence and GrowthSearchTannerCycle must already be compiled. Regenerate
the fixed tree from the growth repository with:

```sh
python3 scripts/growth/prepare_moore_tree.py
```

Tests check a length-seven route, the K4 cubic short-cycle conclusion, and the
failure of the branching premise for a single edge. No new search or benchmark
was run. The raw compiler/axiom output is in verified-moore-bound.log.
