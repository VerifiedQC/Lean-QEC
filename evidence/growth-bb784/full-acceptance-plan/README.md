# Provisional BB784 full acceptance plan — revision in progress

The 247-piece layout is provisional and is being replaced after length-stratified
diagnostics, especially for raw root 1. Do not launch this layout.

Source: 78cb504. Owner decision about full compiled acceptance remains pending.
Root coverage is now proved, and the final theorem still needs full acceptance.

## Existing root-0 diagnostic

On 2026-12-11 about 13:32 UTC, PID 41530 remained active at 100% CPU, after
13h09m of search. Its driver PID is 41434, its cap is 2,000,000,000 nodes and
wall timeout is 259200 seconds. run.log is empty: the program prints only at
termination. No live node count exists, so elapsed time is NOT converted into
completed nodes. This old diagnostic is not an acceptance fact and will not
silently be imported as one.

## Exact proposed pieces

pieces.json gives each root's filtered position AND original export index.
All roots use original fuel 23, distance 23, actual budget 22. Frontier jobs
retain the exact remaining fuel computed by splitJobs; never reset it to 23.

* Root 0: depth 6, 12,791 exact Lean-generated frontier jobs; 64 logical workers,
  owner(i)=i mod 64. Each owns 199 or 200 jobs and allows 1,000,000 nodes PER JOB.
  Each logical worker yields one native acceptance fact, for 64 total.
* Positions 1..729: 183 batches, positions [1+4j, min(4+4j,729)], j=0..182.
  Depth zero, one logical worker per root, per-root cap 100,000,000. One native
  fact checks the conjunction for all one-to-four roots in each batch: 183 facts.
* Initial proposal: 247 acceptance facts, plus small structural/table checks.
  Four new proof processes at most. A failed/capped batch is inconclusive; preserve
  logs, split that batch or raise its documented cap, and regenerate its obligation.
  The final count can grow; no amount of partial success proves the missing pieces.

## Composition

For each root, instantiate sharedRoots_singleton_of_splitWorkers with its actual
rootCheck, table check, original fuel 23, depth, owner and individual caps.
For root 0, all 64 worker equalities are required. For every other root, the
single depth-zero worker equality is obtained from its batch conjunction.
Then sharedRoots_flatten combines singleton roots at the SAME fuel 23. Prove
that their flattened list equals BB784CycleRoots.roots in exactly the original
filtered order. Apply BB784MatchedCertificate.distance_eq_24 23 to the result.
No copied C/Python states, console output or operator-supplied true assertions
may substitute for a Lean native_decide acceptance fact. A small batching bridge
and concrete worker modules still need implementation and compilation before launch.

## Estimates and limits

The root-0 deterministic sample had mean 47,318.805 nodes over 200/12,791 jobs.
Multiplication gives about 605.3 million nodes for root 0 and 9.42--9.46 million
per worker (18.0--18.1 min at the old ~8,700 nodes/s). These are planning scenarios,
not validated forecasts; no confidence interval or maximum unsampled size is known.
Every exact worker's arithmetic is recorded in pieces.json. The total proof work
also includes frontier setup, compilation and kernel checks, which these numbers
omit. Counts from the split traversal need not equal the unsplit diagnostic.

The other 729 roots have no reliable per-piece forecasts. Original roots 10 and
20 previously completed at 9,035,605 and 12,764,291 nodes (under the recorded older
diagnostic configuration); do not extrapolate those two to every root. The prior
reviewer's 2.6 billion / 83 single-core hours is an unmeasured whole-run scenario,
not a bound. Four processes could imply roughly 21 hours only under ideal scaling;
actual elapsed time may be longer. No resource/time guarantee is available.

Before acceptance runs, build and validate a current-source proof path. Existing
archived-object diagnostic execution is not sufficient: the earlier full-CSS native
rebuild resource failure must not be hidden by a stub or a copied Boolean. Preserve
source/toolchain/executable hashes, per-piece exit status, acceptance, counts where
instrumented, and timings separated from setup/compilation. Native fact axiom lists
are part of the final report. Never present bare program acceptance as kernel replay.
