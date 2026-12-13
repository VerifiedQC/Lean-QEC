# BB784 search leaves

The target is the Bravyi et al. CSS code with 784 physical qubits. The check
matrices each have rank 380. A logical operator of weight 24 gives an upper
bound. To rule out lower weights, the checker searches supports of size at
most 22 after proving that every candidate has even weight.

## Checked result (13 December 2026)

Lean 4.30.0 on Apple silicon accepted [BB784_exact](../../../LeanQEC/Stabilizer/Examples/BB/BB784Distance.lean)
with no remaining hypotheses. The stabilizer code encodes 24 logical qubits
and has distance exactly 24. The [axiom check](CheckBB784Axioms.log) passed
for all four public theorems. It allows the three standard axioms and names
matching Lean's native_decide convention. It checks for each of the 285
leaf results. The full dependency list for the combined theorem appears in
[BB784Distance.log](BB784Distance.log).

Four workers completed the search in about 4 h 31 min elapsed, totaling
17.98 worker-hours. The largest individual worker peak RSS was 440.46 MiB
(rounded up). Final assembly with Mathlib ran separately in the foreground.
[BB784Acceptance](BB784Acceptance.log) peaked at 5.33 GiB. The 4 GB limit
applied to the background search only.

* [audit.json](audit.json) records timings, memory and SHA-256 digests.
  [worker-logs.json](worker-logs.json) stores the original log text by part.
* [paths-full.json](paths-full.json) records project imports for 374 modules,
  including the entry point. A recursive Lean --deps check found the expected
  oleans in a single LeanQEC library directory. Paths are relative to it.
* This run used cached Lake dependencies and a shared build directory.
  The final two modules were elaborated with lean -o, followed by
  scripts/CheckBB784Axioms.lean and another receipt audit. The fresh-checkout
  script below packages these steps for replay. A second end-to-end run
  from a fresh checkout has not been performed.

## Proof structure

* `GrowthSearchKernel.lean` contains the executable definitions. It imports
  only Lean's Init. The generic proofs import those exact definitions.
* `BB784Data.lean` contains the concrete tables, reducer and raw roots.
  `BB784SparseInput`, `BB784SparseBasis` and `BB784CycleRoots` check them.
* `BB784Leaf.lean` describes 285 proof obligations. The first two roots are
  divided among 64 and 44 workers at depth six. Each job keeps its remaining
  depth, support, syndrome and forbidden bits. For the other 728 roots, each
  batch checks one, two or up to six roots. Reaching a cap returns failure.
* `GrowthSearchSparseFast.fastSplitWorker_sound` proves that fast acceptance
  implies acceptance by the reference worker with the same cap. The optimized
  traversal enumerates just the set bits of the syndrome, stops the coverage
  test at the first adequate choice, and calculates overlap counts on demand.
  It only reduces a candidate against the stabilizer basis at zero syndrome.
* `BB784FastPlan.of_fast` relates each fast leaf to its reference obligation.
  `BB784Assembly.assemble` uses a definitional equality for the complete ordered
  work list and the proof of the number of roots. It lifts all the leaf results
  to acceptance of the 730 filtered roots. Coverage of all candidate supports
  is supplied separately by `BB784MatchedCertificate`.
* `BB784Acceptance` imports all 285 leaf theorems. The public statements are
  in `LeanQEC/Stabilizer/Examples/BB/BB784Distance.lean`. An omitted or failed
  leaf blocks the full proof. The run below completed all 285 leaves.

The concrete computations use `native_decide`, including each search leaf.
The trusted execution path includes Lean's compiler and runtime, leanc -O3,
the linker, and the actual library loaded by --load-dynlib. That flag does
not check correspondence with Lean declarations. Lean imports also do not
verify the current contents of a module's transitive dependencies. The logical connections
are Lean proofs. Console output, external search results and JSON receipts
are never read by the proof. Axiom checking additionally requires all 285
leaf computations to occur in the final theorem dependency lists.

## Binding the worker to its proof

The runner uses one lib directory for search and assembly. It records SHA-256
for the source, olean, generated C and object of GrowthSearchKernel, BB784Data
and BB784Leaf, plus the shared library. The replay independently rebuilds
these three modules in a different directory. The audit compares all of the
artifacts byte for byte by digest, and checks the in-use files against the
recorded manifest. It checks every piece source, olean and log as well.
These checks detect accidental mixing. They cannot prove compiler correctness.

In the initial run, individual receipts from launch recorded the leaf olean
and shared library hashes. The expanded input manifest was taken during the
run after review. All three oleans predate the first worker, the core proof
and leaf jobs shared that directory, and an independent rebuild matched all
three oleans, all C and object files and the loaded library. Subsequent runs
record the expanded manifest before starting the workers.

## Replay from the repository root

Use the pinned toolchain and Lake dependencies. With the dependencies already
installed, the complete replay command is:

```sh
BB784_JOBS=4 scripts/growth/replay_bb784.sh
```

To reproduce only the lightweight part on macOS, including the failure and
success controls and an individual leaf:

```sh
scripts/growth/build_bb784_leaves.sh
cache="$PWD/.lake/bb784"
LEAN_PATH="$cache/lib" python3 scripts/growth/run_bb784.py \
  --lib "$cache/lib" --receipts "$cache/results" \
  --dynlib "$cache/slim.dylib" --only 0
```

The lightweight build translates three Lean modules to C using Lean, compiles
the generated C with leanc, and links a shared library for the interpreter.
There is no manually written C, foreign Boolean or replacement initializer.
Use a fresh cache for an independent replay. Full Mathlib elaboration for the
mathematical proofs and final assembly still needs more memory than a leaf.

The plan was frozen in `../full-acceptance-plan/pieces.json` before execution.
Regenerate the leaf sources and assembly using:

```sh
python3 scripts/bb784_parts.py
python3 scripts/bb784_assemble.py > LeanQEC/Stabilizer/Examples/BB/BB784Acceptance.lean
```
