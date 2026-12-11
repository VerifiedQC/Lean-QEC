# Predetermined length-stratified diagnostics

Requested/reviewed in task #14 (22d1deae,95e6fb6c); not formal acceptance.
Input.json fixes six roots from each retained length-6/7 stratum, evenly spaced
by original index, before execution. Each starts at 1e6 nodes and automatically
retries at 5e7 only if it finishes with UNKNOWN. Both attempts are retained.
Root 1 uses depth 6 and 200 indices floor(j*frontierSize/200), partitioned by
j mod 4; each job has cap 1e6. Four processes maximum, alongside the old root0.
Reports distinguish setup, per-search time, acceptance and censoring. An UNKNOWN
observation is not counted as a completed subtree or used as a completed mean.

The executable uses a freshly compiled entry and archived hash-checked dependency
objects, including Split.o. This is only a diagnostic path, not a proof/native fact.
Build and run drivers plus source hashes are retained. Build drivers are run from
workspace reports/qec-native-review, not directly from this archived directory.
