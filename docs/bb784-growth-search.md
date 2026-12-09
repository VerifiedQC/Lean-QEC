# BB784 structured search: untrusted search complete, Lean checker pending

This development implements the structural search described in arXiv:2612.06857, rather than scaling the prior SAT certificates. It is a new implementation, not the authors' released program.

The current C++ run exhausts all 736 short-cycle orbit representatives at cutoff 23 (22 after the even-weight reduction). All ten partitions finish, totaling 689,801,171 visited nodes. The slowest partition reports 268.436 seconds, excluding setup and compilation; other proof work overlapped this run, so these figures are diagnostic rather than a performance comparison with the paper. The raw partition logs and receipt are in `evidence/growth-bb784/`.

**This is not a Lean-certified lower bound.** The existing Lean result remains d ≤ 24. `GrowthSearchBounds.lean` proves reusable algebraic reductions: odd column parity forces even kernel-vector weight; every nontrivial logical vector has a minimum-weight representative; such a representative overlaps any stabilizer in at most half its support, and contains no nonempty proper zero-syndrome support. Their axiom closure contains only the three usual standard axioms. These lemmas state their hypotheses explicitly; they do not certify the C++ program. A verified reference executable search now exists (see below), but the BB784 cycle-root coverage, symmetry/earlier-cycle restrictions, efficient concrete evaluation, and final `SectorLowerBound ... 24` theorem are still required.

The search checks translation and y-reflection symmetry on both input matrices. It uses minimum-logical-support growth through unsatisfied checks, syndrome-cover counting, stabilizer-generator overlap bounds, short chordless-cycle roots and rejection of earlier root orbits. It checks the column-weight-three and pairwise-row-overlap assumptions before using cycle roots. Near a leaf, a precomputed table exhaustively searches completions of at most three bits. Table hashing is only an index: all colliding entries remain present and an actual zero-syndrome/non-rowspace test is required to report a counterexample. Lexicographic tie-breaking among stabilizer cosets is not used.

The X/Z correspondence is checked by explicit coordinate inversion and exchange of the two blocks, for both the check and stabilizer matrices. This is currently a Python finite check; its preservation theorem must also be integrated into Lean.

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
halts at any zero-syndrome node. The C++ cycle-orbit roots, earlier-cycle exclusion,
symmetry transport, trivial-leaf pruning, minimum-degree heuristic and efficient
representation have not yet been connected to it. No BB784 certificate has been
evaluated by this checker. In particular, the untrusted 736-root receipt cannot be
passed to the singleton certificate theorem.

With the pinned dependencies available, build the complete reference example with:

```sh
lake build LeanQEC.Stabilizer.GrowthSearchCheckerTests
```

The successful module checks and printed axiom closures are recorded in
`evidence/growth-bb784/verified-reference-checker.log`.
