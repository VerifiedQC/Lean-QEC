# Native worker-overhead diagnostic

Source checkpoint: 2ebbedc, Lean 4.30.0, leanc -O3, Mac-mini-Office.
Freshly elaborated Split module and Probe entry, linked with 8,549 archived
objects from a2d2101. Manifest records C and object hashes and fresh artifact
hashes. This is diagnostic object reuse, not a fresh project build or theorem.
Root-0 search ran concurrently; these are not isolated throughput measurements.

Fixture: one parity row, no stabilizers, and an even-parity reducer basis.
Splitting one level produces n-1 children, each accepted with allowance 1.
Both variants include frontier construction and worker checks. The sequential
comparator visits every job directly, bypassing the index/owner interface;
it has no equivalence proof and must not be used to establish a lower bound.
All 100 repetitions of both methods returned true at each size.

| n | Jobs | Indexed total ms | Sequential total ms |
|---|---:|---:|---:|
|128|127|23|22|
|256|255|83|80|
|512|511|314|308|
|1024|1023|1262|1221|

Generated Split.c: splitWorker___redArg calls splitJobs once, then captures the
list in its lambda (lines 518–542). The lambda uses List_get on assigned indices
(line 464); it does not call splitJobs. Thus repeated frontier construction is
not present in this compiler output. Linear list indexing remains. The fixture's
basis reductions also grow with n, so these timings do not isolate indexing
complexity or predict large BB784 frontiers. No performance change is made on
this evidence; inspect actual BB784 frontier sizes before selecting an executor.

Reproduce in the existing workspace layout: place these probe files under
reports/qec-worker-overhead. From Lean-QEC-distance, use lake env lean with
--root pointing to Lean-QEC-growth to generate Split.c from
LeanQEC/Stabilizer/GrowthSearchSparseSplit.lean; generate Probe.c similarly with
--root pointing to the probe directory. Run PATH="$HOME/.elan/bin:$PATH"
python3 reports/qec-worker-overhead/build.py from workspace root. The script
requires the archived dependency objects and validates their C hashes. All
native results remain diagnostic; no BB784 coverage claim follows.
