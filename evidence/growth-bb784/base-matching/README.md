# Two-basepoint root matching

The exact proved Lean cycle enumerator was run with `lake env lean --run
Enumerate.lean` from Lean-QEC-distance (Lean 4.30.0). This is bytecode execution,
not a native executable timing. Enumeration plus printing took 11896 ms and
11810 ms, respectively; import/setup time is excluded. These are diagnostics.

| Base | 3 bits | 4 bits | 5 bits | 6 bits | 7 bits | Total | Distinct roots matched |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 6 | 36 | 186 | 1366 | 9452 | 11046 | 733 |
| 392 | 6 | 36 | 186 | 1196 | 8202 | 9626 | 727 |

All 20672 traces found a witness; no output was discarded or modified. Matching
allows containment, not just equality. The deterministic discovery selects the
first stored witness for the smallest matching subset. Different valid choices
may therefore yield different counts of distinct matched roots.

`match_base_cycles.py DIRECTORY` checks raw exported masks against the Lean
source, builds translated/reflected root keys, then finds a subset witness for
each trace. Its output is untrusted. `prepare_base_matching.py witnesses.json`
materializes these witnesses in BB784MatchedRoots.lean. Neither Python program
is part of the proof trust base: BB784MatchingChecker checks membership in raw,
empty forbidden sets and actual coordinate containment for each exact Lean trace.
Its soundness theorem proves BaseMatches from two successful Boolean checks.
Missing, extra, out-of-range or unsuitable witnesses cannot certify a trace.

Raw trace/witness files are gzip-compressed with zero timestamps. Decompress
before rerunning the Python scripts. The trace log is diagnostic; the Lean
acceptance theorem recomputes cyclesAt from the static checked matrices.

The 730 filtered search roots' acceptance remains separate and unproved here.
Thus this work alone does not establish the BB784 lower bound.

## Verified result

BB784MatchedRoots.baseMatches passed with exactly the standard three axioms
plus two new native_decide facts, one for each basepoint. The structural
BB784MatchedCertificate.rawCovers23 additionally inherits five existing native
matrix/incidence/translation facts. The conditional distance theorem retains
its prior CSS, upper-witness, basis and reflection dependencies; see the complete
axiom list in verified-matching.log. No `sorry` or new explicit axiom declaration
was introduced. The two-basepoint union matched all 736 distinct raw roots.

Negative controls reject mismatched list lengths, index 736 (outside raw), and
a root offered for a singleton trace. Generated witnesses replay byte-identically.

## Native proof evaluation receipt

A separate successful replay used `lake env lean -Dtrace.profiler=true
-Dtrace.profiler.threshold=1000 --root=../Lean-QEC-growth
../Lean-QEC-growth/LeanQEC/Stabilizer/Examples/BB/BB784MatchedRoots.lean`
under `/usr/bin/time -p`, from Lean-QEC-distance. Wall time was 124.06 s
(user 145.21 s, system 4.02 s). Lean's asynchronous profiler reports 60.531 s
for checked0 and 112.440 s for checked392. These are native_decide proof-task
latencies, including compilation/kernel work, not isolated search throughput;
they overlap and must not be summed. In particular checked392 includes 58.813 s
in kernel checking its generated declaration. Pure native execution time has not
been separated from those costs. Full profile is retained as native-profile.log.gz.
