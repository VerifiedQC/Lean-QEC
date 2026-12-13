# BB784 exact distance and dimension

[BB784_exact](../LeanQEC/Stabilizer/Examples/BB/BB784Distance.lean) proves
that the 784-qubit stabilizer code has logical dimension 2^24 and distance
24. The proof combines a rank calculation, a weight-24 witness and a
Lean-checked lower bound. All 285 search theorems passed. They cover 730
roots after six inadmissible roots are removed. This proof uses no C++
search results or earlier-cycle pruning.

See the [proof guide and replay instructions](../evidence/growth-bb784/leaf-checks/README.md)
for the native compiler and shared-library trust assumptions, memory use,
audit and logs.

## Historical development notes

The following entries describe earlier stages in chronological order.
Open obligations and runtime estimates refer to those stages.

This development implements the structural search described in arXiv:2612.06857, rather than scaling the prior SAT certificates. It is a new implementation, not the authors' released program.

The current C++ run exhausts all 736 short-cycle orbit representatives at cutoff 23 (22 after the even-weight reduction). All ten partitions finish, totaling 689,801,171 visited nodes. The slowest partition reports 268.436 seconds, excluding setup and compilation; other proof work overlapped this run, so these figures are diagnostic rather than a performance comparison with the paper. The raw partition logs and receipt are in `evidence/growth-bb784/`.

**This is not a Lean-certified lower bound.** The existing Lean result remains d ≤ 24. `GrowthSearchBounds.lean` proves reusable algebraic reductions: odd column parity forces even kernel-vector weight; every nontrivial logical vector has a minimum-weight representative; such a representative overlaps any stabilizer in at most half its support, and contains no nonempty proper zero-syndrome support. Their axiom closure contains only the three usual standard axioms. These lemmas state their hypotheses explicitly; they do not certify the C++ program. A verified reference executable search now exists (see below), but the BB784 cycle-root coverage, symmetry/earlier-cycle restrictions, efficient concrete evaluation, and final `SectorLowerBound ... 24` theorem are still required.

The search checks translation and y-reflection symmetry on both input matrices. It uses minimum-logical-support growth through unsatisfied checks, syndrome-cover counting, stabilizer-generator overlap bounds, short chordless-cycle roots and rejection of earlier root orbits. It checks the column-weight-three and pairwise-row-overlap assumptions before using cycle roots. Near a leaf, a precomputed table exhaustively searches completions of at most three bits. Table hashing is only an index: all colliding entries remain present and an actual zero-syndrome/non-rowspace test is required to report a counterexample. Lexicographic tie-breaking among stabilizer cosets is not used.

The X/Z correspondence is checked by explicit coordinate inversion and exchange of the two blocks, for both the check and stabilizer matrices. It is now integrated into Lean in `BB784Symmetry.lean`, with a pure-kernel generic transport theorem and explicitly disclosed native evaluation of the concrete finite identities (details below).

Validation includes complete vector enumeration on 80 small random CSS inputs for the basic/counting/stabilizer search, BB72 and BB144 exclusion tests, and matching-distance counterexamples. These tests are not a soundness proof. BB144's original staged implementation visited approximately 29 million / 4 million / 186 thousand / 156 thousand nodes with the four successive options; later parity and orbit improvements change these counts.

Reproduce without CI:

```sh
python3 scripts/growth/replay.py --output /tmp/bb784-fresh-search --jobs 10
c++ -O3 -std=c++17 scripts/growth/search.cpp -o /tmp/bb-growth
python3 scripts/growth/test_small.py /tmp/bb-growth
lake env lean LeanQEC/Stabilizer/GrowthSearchBounds.lean
```

The output directory must not exist, avoiding stale evidence. A node-budget stop is reported as incomplete and never as exclusion. CI remains disabled by user instruction.

## Search review follow-up

A second full run using the current source is preserved under `evidence/growth-bb784/replay-positive/`. It reproduces the same 689,801,171 nodes and all 736 roots, after first finding and independently checking a weight-24 logical vector. The positive check verifies uniqueness/range, zero syndrome, and a rank increase over the stabilizer rows. `replay.py` now requires this control before reporting a complete exclusion. The earlier receipt at this directory's parent is the original source snapshot, not the current-source replay.

`ablate.py` can disable reflection, earlier-cycle exclusion, max-cover pruning, and the final pair lookup individually or together. The committed pilot capped partition 0 (of 10) at 10,000,000 nodes for each configuration. **Every configuration, including the baseline, was incomplete.** This pilot therefore does not decide which reduced rule set can finish BB784, and supplies no additional exclusion evidence. Process times are diagnostic only; other local proof work overlapped these experiments. No speedup claim follows from them.

Example: `python3 scripts/growth/ablate.py --output /tmp/bb784-ablation-new --node-limit 10000000`. Each output must be interpreted with its partition and node limit. In particular, an `excluded` result for just one partition would not establish the whole search result.

The subsequent full ten-partition run with **only pair lookup disabled** finished all 736 roots, with 689,875,470 nodes. Its records are in `evidence/growth-bb784/ablation-full/bb_no_pairs/`. This supports omitting that optimization from a future verified checker. It does not establish that other optimizations can be removed simultaneously; any combined removal needs its own complete run. The max-cover-disabled experiment is still separate.


## Verified reference checker (December 9)

`GrowthSearchChecker.lean` implements a conservative Boolean search and proves its
soundness. A `true` result excludes all compatible admissible supports; `false`
includes witnesses and inconclusive recursion-budget stops. The verified pieces are:

- sibling enumeration with cumulative forbidden bits;
- finding a new target bit in any currently unsatisfied check;
- stabilizer-overlap eligibility, including its monotonicity;
- the size and max-cover pruning calculations on the current eligible set;
- exhaustive singleton-root coverage.

`GrowthSearchCertificate.lean` combines this checker with minimum-logical existence
and overlap bounds to produce the actual `SectorLowerBound` contract, conditional
on a true computed certificate and stabilizer/check orthogonality (expressed as
row-space containment in the kernel). There is no assumption that the C++ result
is correct. `GrowthSearchCheckerTests.lean` supplies a complete three-bit example:
kernel-evaluated exclusion below three, the positive control at three, insufficient
fuel controls, targeted max-cover/overlap checks, and a quantified sector lower bound.
All these new proofs have only `propext`, `Classical.choice`, and `Quot.sound` in
their axiom closure; none uses `native_decide`.

This is a reference checker, **not a verified translation of the whole C++ search**.
It uses Finsets, singleton roots and the first unsatisfied check, and conservatively
halts at any zero-syndrome node. The C++ cycle-orbit roots, earlier-cycle exclusion, within-sector orbit symmetry,
minimum-degree heuristic and concrete BB784 evaluation have not yet been connected
to it; the packed representation now has a proved refinement (below). The base `prunedExcludes` conservatively halts at zero-syndrome nodes; the
new `minimalExcludes` additionally performs certified stabilizer pruning (below). No BB784 certificate has been
evaluated by this checker. In particular, the untrusted 736-root receipt cannot be
passed to the singleton certificate theorem.

With the pinned dependencies available, build the complete reference example with:

```sh
lake build LeanQEC.Stabilizer.GrowthSearchCheckerTests
```

The successful module checks and printed axiom closures are recorded in
`evidence/growth-bb784/verified-reference-checker.log`.


### Certified stabilizer pruning and nonempty-stabilizer control

`GrowthSearchTriviality.lean` implements reduction by supplied pivot/vector pairs.
The proof requires only that each supplied row belongs to the stabilizer row space.
If reduction reaches zero, membership is proved; otherwise the result is inconclusive.
Neither echelon completeness nor trust in an external Gaussian-elimination program
is assumed. A wrong pivot/order can lose pruning power but cannot yield a false
membership certificate. `trivialPrune_sound` proves that a nonempty support certified
this way cannot be contained in a minimum logical support.

`minimalExcludes` combines that rule with size/max-cover and overlap eligibility.
`rootsCertificate_sound` connects it to `SectorLowerBound` with an explicit root
coverage premise. A supplied list of cycle roots does not satisfy that premise by
itself. The regression suite now also proves a Steane-sector lower bound of three
with nonempty stabilizers, retains the weight-three positive control, tests a sum
of stabilizer generators, and checks that an unhelpful reducer pivot and the empty
support do not cause false pruning. These proofs still use only the three standard
axioms and kernel evaluation.

### Concrete BB784 reductions and their trust boundary

`SectorPermutation.lean` proves weight, kernel and row-space transport algebraically,
with only the standard axioms. `Examples/BB/BB784Symmetry.lean` instantiates it with
coordinate inversion plus block exchange. The two involutions are now proved algebraically, without native evaluation. The
concrete matrix identity and odd-column premise use **native_decide**, hence trust
Lean's compiled evaluator. Evaluation options are scoped to those two proofs.
Their complete axiom closure is recorded in `verified-bb784-reductions.log`; it is
not described as pure kernel checking. Existing witness/CSS native dependencies
remain visible in the conditional exact-distance theorem as well.

`BB784_sector_lower_bound_iff` transports either sector's lower bound to the other.
`BB784_lower24_of_lower23` uses even kernel-vector weight to lift a bound of 23 to 24.
`BB784_distance_eq_24_of_sector_lower23` then combines both sectors and the existing
weight-24 witness. **It still takes `SectorLowerBound BB784_X BB784_Z 23` as an
unproved input; no unconditional BB784 lower/exact-distance theorem has been added.**

Before attempting a full certified run, the efficient representation and evaluation
cost must be established on a fixed smaller search. No throughput or BB784 runtime
extrapolation is inferred from the three- or seven-bit regression examples.


### Bounded reference-evaluation diagnostics

The first diagnostic used the same singleton/first-unsatisfied/size/overlap/max-cover
configuration in each case, without a reducer basis. Full command time includes
imports and, for native evaluation, compilation. A 45-second wall limit kills the
process group; timeout never counts as a certificate.

| Case | Evaluation | Result | Whole-command seconds |
|---|---|---|---:|
| BB72, exclude ≤0 (setup control) | kernel | checked | 5.34 |
| BB72, exclude ≤0 (setup control) | native | checked | 7.35 |
| BB72, exclude ≤2 | kernel | inconclusive timeout | 45.14 |
| BB72, exclude ≤2 | native | checked | 11.46 |
| BB72, exclude ≤4 | native | inconclusive timeout | 45.12 |
| BB144, exclude ≤10 | native | inconclusive timeout | 45.12 |

These runs do not count search nodes and do not use the C++ short-cycle root family.
They therefore yield **no nodes/second estimate and no BB784 time extrapolation**.
The small setup controls establish that total command time is not pure search time;
subtracting one noisy control from a timeout would not fix the missing node counts.
The next evaluation must use a proved packed representation, instrument node counts,
and reconcile the exact C++ rule/root configuration before extrapolating. The older
~156,000-node BB144 figure came from an earlier search version and is not a guaranteed
count for the current switches/parity reduction.

Raw generated Lean sources, logs, settings and fingerprints are in
`evidence/growth-bb784/reference-feasibility/`. Reproduce after building imports:

```sh
python3 scripts/growth/evaluate_reference.py --output /tmp/reference-check-new \
  --timeout 45 --case 72:3:kernel --case 72:3:native
```


### Packed representation and counted execution

`GrowthSearchMask.lean` proves union/intersection/XOR, insertion, natural-valued
population count, row parity and eligibility against the Finset semantics. Its
short-circuiting recursion returns `(excluded, visitedNodes)`; every entered node,
including a prune or recursion-budget stop, counts once. Later siblings are not
visited after the first inconclusive child.

`GrowthSearchPacked.lean` supplies the actual packed size/max-cover, row-choice and
row-space-reduction callbacks. `minimalSearch_refines` proves that the returned
Boolean equals `minimalExcludes` on decoded inputs, including stabilizer pruning.
This is an executable packed reference search with a proved refinement, not only
a collection of Boolean-operation lemmas. All its proofs use the three standard
axioms. The small packed Steane control excludes below three in 25 visited entries
and retains a weight-three support after 3 entries; kernel-checked controls and
node-count short-circuit tests accompany the refinement proof.

This implementation still selects the **first unsatisfied row**, while the C++
implementation selects one with the fewest eligible bits. It has no cycle-root or
earlier-cycle optimization. Concrete matrix/reducer data and root-family coverage
must be verified before its computed Boolean becomes a sector certificate. The
next diagnostic must reconcile these choices and record visited nodes, setup and
search time separately. No packed BB144 or BB784 runtime result is claimed yet.

Build `LeanQEC.Stabilizer.GrowthSearchPackedTests`; axiom/test output is preserved
in `evidence/growth-bb784/verified-packed-checker.log`.


### Incremental overlap invariant (not yet an optimized full search)

Review of the packed implementation identified excessive per-node work: its
reference population count scans the bit width, and candidate eligibility still
visits all stabilizers. A bit-mask type alone is not an efficiency guarantee.
No throughput claim is made for that implementation.

`GrowthSearchSparse.lean` now proves a cheaper eligibility step. Given correct
incidence lists, precomputed stabilizer weights, and a valid parent state, it checks
only stabilizers containing the new bit. The parent invariant records exact cached
size/overlap counts and all existing overlap bounds. `add_valid_of_sparse` proves
that an accepted addition preserves those facts with incremental updates; sibling
forbidding preserves them too. The negative test deliberately demonstrates why
omitting the parent invariant would be unsound for a local check.

These primitives are **not yet wired into a full sparse search**. The cached syndrome
now has a proved one-column-XOR update, and sparse max-cover is proved equivalent:
it considers only bits touching an unsatisfied check, while omitted bits contribute
zero; duplicates do not alter the maximum. Column coverage itself scans only that
column's incident checks. Sparse row-choice and whole-recursion invariant integration
remain before the planned BB144 node-count/throughput comparison. Its proof/test log is
`verified-sparse-invariants.log`.

`GrowthSearchSparseInput.lean` adds a checked input boundary. `Tables.check`
validates the row supports (including ordering), check/stabilizer incidence,
stabilizer weights, and column transpose. `prepare` returns no state if either
that check or the root overlap/syndrome check fails; rejection is not exclusion.
`prepare_sound` proves that every returned state has both static correctness and
`RuntimeValid`. This is a generic validation mechanism, not yet an instantiated
BB784 certificate.

`materialize_eq` proves that storing overlap counters in `Array.ofFn` preserves
the state. `extend_valid` composes the XOR update with materialization. Subsequent
counter reads index one array, although constructing that array visits all
stabilizers at each extension; no performance improvement is claimed without
measurement. Updating only incident array entries remains a possible refinement.
Positive and malformed-input tests cover the root syndrome, root overlap bound,
missing row support, duplicate check entries, wrong weights and wrong columns.
The standard-three-axiom audit is `verified-sparse-input.log`.

`GrowthSearchSparseBranches.lean` now supplies the cached-state recursive engine.
Its branch projection is exactly the packed branch list, including sibling order
and cumulative forbidden bits. Every generated child preserves `RuntimeValid`
when the parent choices passed eligibility. `run_refines` proves Boolean equality
to the packed engine by induction through those valid children, assuming correct
prune, halt and choice callbacks on valid states. Those callback premises are instantiated by the sparse policy below;
concrete BB inputs and cycle coverage remain separate obligations. Tests check sibling supports/forbidden masks,
accepted children, counted stops and short-circuit behavior. The proof does not
yet assert equality of the instrumentation counts. See
`verified-sparse-branches.log` for the standard-three-axiom audit.

Toolchain note: these source trees and the diagnostic receipts use the repository's
pinned Lean **v4.30.0**. `--lake-dir` is an optional local dependency-cache location;
the absolute path in the receipts is specific to this machine. On a clean checkout,
build the imports in that checkout and omit `--lake-dir` (its default is the repo).


`GrowthSearchSparsePolicy.lean` instantiates the callbacks: it chooses the first
unsatisfied row from the cached syndrome, filters that row's certified sparse
support by eligibility, and combines cached-size/max-cover pruning with the
packed row-space reducer. `choices_refines` preserves exact branch order as well
as membership; `prune_refines` and `minimalSearch_refines` connect the complete
policy to the packed search. `minimalSearch_certificate` then connects its Boolean
result to the original mathematical `minimalExcludes` checker.

`checkedSearch` rejects bad tables or root caches with `none`. Its acceptance
theorem produces a prepared root accepted by `minimalExcludes`; it does not
assert a code distance without the existing certificate conditions on generators,
reducer rows, root coverage and the relation to the concrete CSS code. Toy tests
compare every valid 3-bit support/forbidden/syndrome combination at budgets and
fuel 0–3, and test malformed inputs and nontrivial zero-syndrome branches.

The callback-based policy is retained as a reference; the shared path below
computes one unsatisfied-row list per node. Avoiding full-array counter updates
and concrete BB144/BB784 evaluation remain outstanding. No new code-distance bound or
performance claim follows from this change. The generic proof audit is retained
in `evidence/growth-bb784/verified-sparse-policy.log`.


`GrowthSearchSparseRoots.lean` adds a root-list interface whose successful Boolean
result implies `rootsCertificate` on the exact chosen/forbidden masks. It checks
`Tables.Correct` once for the whole list and only `rootCheck` per root. Root checks
validate overlap limits and supplied syndromes, **not forbidden-bit coverage**.
Forbidden bits narrow the claimed search domain; proving that every target is
compatible with some supplied root remains the explicit `coverage` obligation
of `rootsCertificate_sound`. No unverified orbit list is treated as complete.

`GrowthSearchSparseShared.lean` binds the unsatisfied-row list once in `analyze`
and shares it among max-cover, halting and branching. `runShared_eq` proves equality
of the full `(Bool, nodeCount)` result with the cached reference path, for all
states and fuel values. `sharedRoots_certificate` composes that equality with the
root-list bridge. This establishes semantic preservation, not a speed claim.

Steane end-to-end tests use its three rows, row-space reducer and all seven
singleton roots. Both root entry points exclude weight at most two and detect a
weight-three logical operator; zero fuel, malformed weights and an incorrect
syndrome are rejected. The shared path's full results, including counts, also
match the reference at all seven roots. These tests use kernel `decide`.

### BB144 sparse-executor diagnostics (Dec 10)

The generated input is BB144 X-sector, from `matrices.py 144 x`. These are
**Lean `--run` bytecode measurements**, not native executable measurements or
new distance theorems. The measured execution interval includes table validation,
root checks and per-root logging, but excludes Lean startup/elaboration.

| Input/rules | Root completion | Nodes | Execution interval |
|---|---:|---:|---:|
| Lean, all singleton roots, budget 11 | 144/144 excluded | 403,556 | 50.169 s |
| Lean, overlap-valid cycle representatives, budget 11 | 134/134 excluded | 46,467 | 5.629 s |
| Lean positive control, same cycles, budget 12 | rejected exclusion at first root | 512 | 0.122 s |
| Current C++, cycle mode, requested cutoff 11 | complete | 4,623 | 0.0067 s |

The Lean completed runs process about 8,000 nodes/s in this environment. This is
not an apples-to-apples speed comparison: C++ lowers the cutoff to 10 by parity,
uses earlier/shorter-cycle exclusion, different row selection and completion
rules; Lean currently uses the verified first-unsatisfied-row policy and budget
11. The earlier informal C++ estimate of 156,000 nodes is not this configuration.
Native-executable throughput remains unmeasured.

The exporter produced 143 cycle representatives; nine violate the half-overlap
condition. The first Lean run rejected such a root, as intended. A separate,
explicit overlap filter left 134 roots; both the rejected run and the filter
counts are retained. The cycle-family completeness and symmetry transport are
**not proved**, so its successful execution cannot establish a distance bound.
The positive control records a false exclusion result, not an extracted witness.
A 0.01-second timeout control records `TIMEOUT_INCONCLUSIVE`, never acceptance.

Reproduction (each output directory must be new):

```sh
python3 scripts/growth/matrices.py 144 x /tmp/bb144.txt
python3 scripts/growth/export_cycles.py --matrix /tmp/bb144.txt --cutoff 11 \
  --l 12 --m 6 --output /tmp/bb144-roots
python3 scripts/growth/evaluate_sparse.py --matrix /tmp/bb144.txt --distance 12 \
  --output /tmp/bb144-singletons --timeout 60
python3 scripts/growth/evaluate_sparse.py --matrix /tmp/bb144.txt --distance 12 \
  --cycle-roots /tmp/bb144-roots/valid-cycles.json --output /tmp/bb144-cycles --timeout 60
```

Build the imported sparse modules first; an existing pinned dependency cache can
be selected with `--lake-dir`. Generated Lean inputs, raw logs, rejected/timeout
controls, C++ exporter source and hashes are in `evidence/growth-bb784/sparse-bb144`.
The exporter exits immediately after writing roots and never reports exclusion.

## Global node allowance and native execution (December 10)

`GrowthSearchSparseLimit.runLimited` adds a global node allowance, shared across
sibling subtrees, independently of the existing depth fuel. It returns `none`
on allowance exhaustion. A completed `some (excluded, nodes)` exactly equals
`runShared` (both fields), never exceeds the allowance, and is guaranteed when
the unbounded run's count fits. A fourth theorem characterizes exhaustion exactly as an uncapped count above
the allowance. All four theorems use only standard axioms.
Kernel tests cover 896 small cap/depth/budget/root combinations and explicit
cross-sibling and short-circuit controls. Depth exhaustion remains a completed
non-exclusion result; neither it nor `none` certifies a lower bound.

`scripts/growth/build_native.py` compiles the generated diagnostic and the
transitive C initializer closure from compatible Lake caches, preserving package
symbol prefixes. Missing project C modules are generated with Lean; no C or Lean
function is replaced or stubbed. An object cache records toolchain and `-O3`
flags; a response file avoids the operating system argument-length limit.
The build manifest records the Lean version, C hashes and executable hash.
The caller must provide compiled imports matching the project sources. Native
execution trusts the Lean compiler and C compiler and is diagnostic, not a new
Lean theorem. Generated executables and object files are not committed.

The evaluator now accepts `--native --native-cache <cache>` and optional
`--node-limit N`. Limit exhaustion is `NODE_LIMIT_INCONCLUSIVE`; the log reports
the allowance separately from node counts of completed roots. Static validation
and root-state preparation are timed separately from search. Process startup
and C compilation are outside the reported search interval. Invoke the script
from the directory selecting the intended Lean toolchain; `lake --dir` alone
does not select an elan toolchain.

On the same BB144 inputs and policies as the bytecode diagnostics, native
execution gives 46,467 nodes for 134 valid cycle roots (setup 119 ms, search
935 ms), and 403,556 nodes for 144 cumulative-forbidden singleton roots
(setup 114 ms, search 8,356 ms). Search throughput is approximately 49,700 and
48,300 nodes/s respectively. These are one-run observations, not a benchmark
distribution. The cycle list still has no coverage proof. The C++ comparison
uses additional pruning and is not an equal-tree throughput comparison.

For BB784, exported cycle indices 0, 10 and 20 are the first three roots of
partition 0 in the recorded ten-part no-pair-lookup C++ run, the slowest partition.
Their supports are recorded in `native-bb784/selection.json`; all pass the root
checks. Each separate native run exhausted an allowance of 100,000 nodes:

| Exported index | Setup (ms) | Search to cap (ms) | Result |
|---|---:|---:|---|
| 0 | 1504 | 11917 | inconclusive |
| 10 | 1491 | 11798 | inconclusive |
| 20 | 1509 | 11894 | inconclusive |

This gives only capped-prefix throughput (about 8.4 thousand nodes/s), not total
root sizes, a ratio of Lean/C++ tree sizes, or a BB784 lower bound. The root list
uses no earlier-cycle prohibitions and the Lean policy still selects the first
unsatisfied row. These trials do not justify extrapolating BB144 throughput to
BB784. Cycle coverage and concrete correspondence to the BB784 Lean matrices
remain unproved. The previously proved distance-24 result is still conditional
on a sector lower bound that has not been discharged.

Example reproduction from the compatible Lake/toolchain directory (adjust paths):

```sh
python3 ../Lean-QEC-growth/scripts/growth/evaluate_sparse.py \
  --matrix ../Lean-QEC-growth/evidence/growth-bb784/native-bb784/matrix.txt \
  --distance 23 \
  --cycle-roots ../Lean-QEC-growth/evidence/growth-bb784/native-bb784/root-0.json \
  --node-limit 100000 --native --native-cache ../reports/native-cache \
  --lake-dir . --output ../reports/bb784-root0-replay --timeout 60
```

The cache must include compatible compiled imports and package C files. New
project C modules are regenerated from current sources on each build; source and
C fingerprints are recorded. A clean cache needs thousands of C compilations;
the per-case build durations in receipts reused the first compiled object cache.
Do not interpret those durations as clean-build measurements.

The native one-node allowance control is inconclusive as required. The positive
BB144 control (distance parameter 13, allowance 100,000) returns non-exclusion
after 512 nodes, matching the prior bytecode control; no witness is extracted.
After strengthening the build helper to regenerate local project C, all 8,549
dependency C hashes matched the preceding capped native build exactly (excluding
the changed generated diagnostic main). Receipts retain the C hashes used for
each observation. The existing invalid-root and timeout controls are retained
under `sparse-bb144`; neither is an acceptance result.

### Receipt correction after review of a2d2101

The original native receipts are retained as historical diagnostics. Their
`source_commit` records the pre-checkpoint HEAD and they do not all identify the
then-uncommitted builder. They must not be read as clean builds of that HEAD.
The corrected builder asks the selected Lean compiler for initializer names,
including package prefixes and escaped underscores, and regenerates every
project module in the linked closure using its Lake setup when package-prefixed.
It fails if any project C module escapes that regeneration check. Receipts record
source/setup/import-artifact hashes and repository state at start and finish.
`source_dirty` covers the listed code/configuration paths; `workspace_dirty`
additionally includes reports and generated evidence. Committed-script reruns
will be stored separately instead of overwriting the historical observations.

The first managed rerun stopped during compilation at the job's 4 GB memory
limit, before executing the diagnostic. The builder now retains only initializer
and dependency indices, rather than all imported C text (~3.2 GB); object hashes
are streamed. It also rejects absent or byte-different project source files in
the evaluator checkout, and records both source paths/hashes. This comparison is
an additional provenance check; compatible current compiled imports remain a
prerequisite. The missing new modules in the evaluator checkout were copied from
the project without overwriting any existing source.

The follow-up attempt exposed an additional transient allocation: one unrelated
cached BB144 certificate C file is 2.7 GB by itself. Indexing now reads at most
64 KiB per line segment, including giant literal-array lines. A full index of
8,616 cached C files used 46,923,776 bytes peak RSS in a standalone macOS check;
this is an index-memory check, not a claim about total Lean/C compiler memory.
Both interrupted attempts are retained as build failures, with no search result.

### Completed root-20 diagnostic using the archived object closure

After three fresh-build attempts stopped before search, the reviewer requested
that the larger diagnostic proceed using the previously working dependency
objects. `native-reuse-f01b6be/root20-50m` records that route explicitly: 8,549
archived dependency objects, checked against their recorded C hashes and with
new object hashes recorded, plus a freshly compiled generated entry point. It
does not claim fresh elaboration of every project module. The unmodified driver
snapshot is archived; its original location was
`reports/qec-native-review/reuse-root20.py` in the workspace layout.

Exported root 20 completed below its 50,000,000-node allowance, returning true
after **12,764,291 nodes**, with 1,489 ms setup and **1,462,603 ms search**
(about 24.4 minutes, 8,727 nodes/s). The recorded C++ no-pair-lookup run used
3,384,047 nodes for this root, computed from the second and third cumulative
counts in `ablation-full/bb_no_pairs/0.log`. Their empirical ratio is **3.7719**.
These are different policies (including earlier-cycle prohibitions and row
selection), so this is not a formal upper bound or a prediction for other roots.
It is neither full root coverage nor a BB784 distance theorem.

### Completed root-10 follow-up

`native-reuse-af63e8e/root10-50m` uses the same explicitly recorded archived-object
route with a fresh entry point. It completed **9,035,605 nodes** below the
50,000,000-node allowance: `excluded=true`, `capped=false`, setup 1,548 ms,
search **1,091,867 ms** (about 18.2 minutes). Root 0 ran concurrently, so this
is not an isolated throughput measurement.

The C++ reference is 284,358,102 − 279,934,203 = **4,423,899 nodes**, giving an
empirical ratio **2.04245**. The exported root JSON matches `ordered[10]`;
`search.cpp` selects indices 0, 10, 20, … for partition 0 of 10. This establishes
the source-level indexing convention, but the historical log itself does not
record individual root identities. The different search policies and missing
coverage proof still prevent interpreting these diagnostics as a distance theorem
or a bound on the remaining search. Root 0 remains a separate pending run.

### Verified search-frontier splitting

`GrowthSearchSparseSplit.lean` defines `splitJobs`, which unfolds a chosen number
of levels into jobs containing both remaining depth fuel and the entire cached
runtime state. Child states come from the existing `branches` function, retaining
cumulative forbidden bits. Pruned, halted and zero-fuel states stay explicit;
a rejecting halt cannot silently disappear as an empty frontier.

`splitJobs_refines` proves equality of the original search Boolean and the
conjunction of all job Booleans. `splitJobs_accepts_of_limited` allows a separate
node allowance for each job: every job must return `some (true, count)` before
the original root is accepted. An exhausted allowance (`none`) is insufficient.
Both theorems use only `propext` and `Quot.sound`. They do not claim equality of
parallel node counts or validate externally modified/omitted job lists.

Kernel-evaluated Steane tests cover split depths 0–4, search fuel 0–3, exclusion
and positive budgets, a genuine multi-job frontier, retention of a rejecting
kernel state, and zero-allowance worker rejection. This supplies the generic
splitting theorem; exporting/reassembling concrete BB784 workers and connecting
all 736 original roots to a coverage proof remain separate work. The already
running root-0 diagnostic is unchanged.

For worker assembly, `splitJobs_accepts_of_indexed` requires results at every
`Fin (splitJobs …).length` index of the Lean-computed list. The further
`splitJobs_accepts_of_workers` theorem accepts any total index-to-worker assignment
and requires each worker to cover every index assigned to it. External scripts
may select indices and allowances, but an exported state is not a theorem input.
A kernel-checked Steane example assembles the frontier across two workers using
index modulo 2. Concrete BB784 evaluation and serialization are not implemented
by these generic assembly lemmas.

`splitWorker` is the executable Boolean interface for this assembly: it enumerates
indices of the same Lean-computed frontier, checks those assigned to the worker
with a fixed per-job allowance, and rejects both `none` and `some (false, …)`.
`splitWorker_sound` converts acceptance to the worker's quantified premise;
`splitWorkers_accepts` combines all worker Booleans, allowing different allowances
per worker. Kernel tests exercise Boolean-based two-worker assembly, zero
allowance and a positive/rejecting frontier. These additions still require the
concrete BB784 definition and driver to instantiate the interface.

`prepare_split.py` now generates a fixed-root Lean module with `workerResult`,
the conditional `assembled` theorem, and an index-only diagnostic command.
Default execution only validates and enumerates the frontier. On BB784 root 0,
depth 3 gives **119 jobs** over 8 workers (15 each, except 14 on worker 7).
No BB784 worker search is claimed by this preparation. The per-job allowance
is distinct from the global allowance in the original root diagnostic.
`evidence/growth-bb784/split-root0-depth3` records the generated input, plan,
and small exclusion/timeout/positive/out-of-range controls. Console acceptance
still must be turned into Lean facts; concrete matrix correspondence and root
coverage remain unproved.

The generated `scan` mode now prints one record per Lean frontier index and
flushes it immediately. Completed jobs report acceptance and visited count;
allowance exhaustion reports `UNKNOWN` and its limit, without inventing a count
that the Option-valued executor did not return. It continues to later indices,
preserving earlier results. All generated files print the assembly theorem's
axioms. The root-0 scan input uses the same 119 jobs and a diagnostic one-million
allowance per job; this is for finding unfinished jobs, not a proposed sufficient
allowance for proving the whole root. Scan completion and distributions are
reported separately after execution.

The deeper root-0 frontiers contain 566, 2,710, 12,791 and 60,290 jobs at depths
4, 5, 6 and 7; depth 8 enumeration was stopped without a result. A predetermined
depth-6 sample of 200 indices (`63*j`, j=0..199), with a million-node allowance
each, **all completed and accepted**. Completed counts had mean 47,318.805,
median 33,583, and maximum 501,372 (index 6,300). The four concurrent groups
finished in roughly 4–6 minutes. Detailed receipts and checked statistics are in
`split-root0-sample6`. This supports retaining depth 6 as a practical candidate;
it does not bound unsampled jobs or establish full-root exclusion.
