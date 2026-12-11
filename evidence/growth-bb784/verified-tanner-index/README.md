# Indexed incidence cycles from paired cycles

GrowthSearchTannerCycle completes the conversion from the previous bipartite
cycle to the explicit IncidenceCycle interface:

- Along a walk starting at a bit vertex, the side of getVert i is determined by
  the parity of i. Hence a closed bit-to-bit walk has even length.
- A bipartite cycle of length 2k yields k indexed bit vertices and k indexed check
  vertices. Both maps are injective, by the cycle's getVert injection theorem.
  Adjacent incidences and the last-to-first wrap are proved explicitly.
- This first IndexedTannerCycle interface allows k = 2, since a four-edge
  bipartite cycle really can exist. LinearIncidence excludes that case: its two
  distinct bit vertices would share two distinct checks. Thus k >= 3.
- For a supportGraph cycle, composition with the prior trail-lifting theorem
  gives an IncidenceCycle H (support x) k with 3 <= k <= the paired-cycle length.
  Every extracted bit belongs to support x because its type is that subtype,
  independently of which vertices cycleBypass removed.

Three audited theorem closures use at most the standard three axioms; no native
facts are added. This is still conditional on a paired-graph cycle being supplied.

Lean 4.30.0 compiled the module and tests with exit 0. Tests construct a four-edge
cycle without linearity and confirm it yields k=2; reject the linearity premise
for that example and odd closed lengths; check modular index wraparound; convert
an indexed triangle on a support subtype; reject two-bit IncidenceCycle values.

```sh
lake build LeanQEC.Stabilizer.GrowthSearchTannerCycleTests
```

Recorded compilation reused the Lean-QEC-distance cache with explicit source root
and olean output paths for Lean-QEC-growth. No new search/performance run occurred.

Still required: the cubic Moore bound giving a paired cycle of length <=7 on at
most 22 vertices; shortest-cycle exclusion of extra-check chords matching the
exporter's pruning; finite orbit enumeration completeness; full acceptance of
the 730 filtered roots. Neither RawCovers nor the BB784 lower bound is proved yet.
