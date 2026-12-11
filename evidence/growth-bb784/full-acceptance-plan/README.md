# Proposed full acceptance plan, revision 2 — not launched

This replaces the provisional 247-piece layout. Owner decisions on trust and
full-run scale remain pending. Completed diagnostics now inform each stratum;
they are not formal acceptance facts. All 730 retained roots are covered below.

## Measured samples and planning extrapolations

| Root length / original root | Population | Completed observations | Observed nodes | Estimated layer nodes | Estimated serial search hours | Ideal four-way share (hours) |
| --- | ---: | --- | --- | ---: | ---: | ---: |
| 3 / root 0 | 1 | 200 of 12,791 depth-6 jobs | mean 47,318.805/job; max 501,372; old-object whole root: 537,334,137 | 605,254,835 | 21.64 | 5.41 |
| 3 / root 1 | 1 | 200 of 13,550 depth-6 jobs | mean 30,681.68/job; max 203,503 | 415,736,764 | 14.88 | 3.72 |
| 5 | 21 | original roots 10,20 | 9,035,605 and 12,764,291 | 228,898,908 | 7.45 | 1.86 |
| 6 | 114 | six predetermined whole roots | 1,984,456–9,130,078; mean 4,694,653.667 | 535,190,518 | 18.77 | 4.69 |
| 7 | 593 | six predetermined whole roots | 342,185–3,316,624; mean 1,473,288.167 | 873,659,883 | 30.79 | 7.70 |
| Total | 730 | samples only | not a measured full run | 2,658,740,908 | 93.54 | 23.38 |

Root 1's 200 samples all accepted, total 6,136,336 nodes. All twelve whole-root
samples eventually accepted. Initial 1e6-node capped attempts are retained;
those roots were retried at 5e7. No final sample is censored. This does NOT bound
any unsampled job. Selection was deterministic, and the length-5 samples were
convenience samples, so there is no confidence interval or unbiasedness claim.

The time columns multiply each stratum's observed mean by its population, then
optionally divide by four. Measurements ran concurrently with other diagnostics
and the old root-0 run. Root-0's historical group elapsed times include setup;
other rows use search-only timings. These are workload-planning scenarios,
not a deadline or speedup guarantee. Formal compilation, native-fact declaration
kernel checking, repeated frontier generation, capped retries and scheduling
imbalance can add substantial time. The older 83-hour estimate is superseded.

## Revised pieces and resource ceiling

pieces.json contains every exact original root index and filtered list position,
worker ownership, cap, fuel and per-piece estimate. revise.py regenerates it.

| Stratum | Partition | Native acceptance facts | Typical estimated nodes/fact | Typical search minutes/fact |
| --- | --- | ---: | ---: | ---: |
| root 0 | depth 6; frontier index modulo 64 | 64 | 9.42–9.46 million | 20.2–20.3 |
| root 1 | depth 6; frontier index modulo 44 | 44 | 9.42–9.45 million | 20.2–20.3 |
| length 5 | one root per batch | 21 | 10.90 million | 21.3 |
| length 6 | two roots per batch | 57 | 9.39 million | 19.8 |
| length 7 | six roots per batch; last has five | 99 | 8.84 million; last 7.37 million | 18.7; last 15.6 |
| Total | | 285 | | |

At most four new proof processes run concurrently. Root 0/1 use a per-frontier-job
cap of 1e7 (raised after review to reduce avoidable retries); other roots use a per-root cap of 5e7. Every root starts at fuel 23,
distance 23, actual budget 22. Subjobs keep the exact remaining fuel returned
by splitJobs; it must never be reset. Capped or rejecting pieces are inconclusive,
with receipts retained. Further splitting or revised caps can increase the fact
count. Estimates describe stratum means, not guarantees for individual roots. Individual
piece duration can differ markedly from its mean; length-7 samples span almost
a factor of ten. Raising a cap does not increase work for jobs already below it.

## Formal composition and trust

Each splitWorker recomputes the actual Lean frontier, including forbidden bits.
For each root, sharedRoots_singleton_of_splitWorkers combines all its worker
facts with rootCheck and the static table check. Ordinary roots use depth zero;
a batch's conjunction supplies its per-root worker equalities. sharedRoots_flatten
then combines singleton roots at the SAME original fuel 23. Check the assembled
list equals BB784CycleRoots.roots in the original filtered order; length strata
happen to follow that order, but the equality must still be proved. Finally apply
BB784MatchedCertificate.distance_eq_24 23.

The proposed 285 facts use the same native_decide trust mechanism as existing
matrix and finite-root-matching facts: correctness proofs are kernel checked,
but actual Boolean evaluation trusts compilation. The difference is the number
of facts and computation volume; each proposed fact is roughly ten million
search nodes on average. This is not kernel replay of the search. The owner
must decide whether to accept this trust scope and execution scale.

Concrete batch bridge/worker modules and current-source proof-driver validation
remain to be completed before full execution. Archived-object diagnostic output
cannot replace a native fact. The previous full-CSS C-regeneration resource issue
must not be hidden by stub initializers or imported console Booleans. Record all
source/toolchain hashes, axiom lists, exit status, caps, setup and proof timings.

## Existing unsplit root-0 diagnostic

The existing run has completed: original exported root 0 accepted without cap
exhaustion at 537,334,137 nodes, search 17.7448 hours. Its console `root=1`
is the completed-root counter. See ../native-reuse-af63e8e/root0-2b for receipts.
Inputs and all 8,549 common dependency C/object hashes match the depth-6 sample;
fuel 23 and budget 22 agree. Whole-root counts include expanded prefix nodes,
which sampled frontier-job counts omit; no count-equivalence theorem is claimed.
The sampled estimate is 12.64% above this observed whole-root count, but the
split-plan estimates and 285-piece partition remain unchanged. This is an
old-object diagnostic, not a new native fact or a full lower-bound proof.

## Evidence

../stratified-diagnostic contains the fixed input selection, compiled-entry
source, build receipt, all initial/retry and root-1 group logs and exit receipts,
results.json, sample-summary.json and summarize.py. All 16 top-level jobs exited
0 without timeout; source/executable and receipt hashes were checked. The binary
is ignored; reproduction uses the recorded build commands and pinned inputs.
The old root-0 sample is in ../split-root0-sample6. No full lower bound is claimed.
