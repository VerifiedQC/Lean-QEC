# Completed original-root-0 diagnostic

Original exported root 0 completed with `excluded=true`, `capped=false`,
537,334,137 nodes, exit 0. Search took 63,881.332 seconds (17.7448 hours),
with 1.585 seconds setup. The console `root=1` is the one-based completed-root
counter, not exported root index 1. The allowance was 2,000,000,000 nodes.

This used a fresh entry and 8,549 archived dependency objects, not a fresh
project rebuild or a Lean native acceptance theorem. The executable started
at af63e8e; repository changes during execution did not change its fixed binary.
Source, executable, driver and build-receipt hashes match summary.json.
The executable is intentionally not committed. driver-snapshot.py preserves the
historical driver and its original workspace-relative paths, not a portable
fresh-build command. The build manifest records the actual commands and inputs.

Comparison with the depth-6 sample: all ten generated input definitions are
byte-identical (tables, basis and root included); both use fuel 23 and budget 22.
All 8,549 common dependency C/object hashes match the sample's dependency receipt
(worker-overhead-2ebbedc/manifest.json.gz). The sample additionally uses Split.o.
Thus the starting state and underlying search policy agree.

Counts are not exactly the same quantity: the whole-root count includes expanded
prefix nodes; frontier job counts omit them. splitJobs preserves remaining fuel,
state and order, but its proved refinement equates Booleans, not counts. Repeated
frontier construction also costs time outside the reported subjob node counts.
The sample extrapolation 605,254,835 is 12.64% above the observed whole-root count;
this is a descriptive comparison, not a measured exact sampling error. Do not
silently replace the split-plan total or per-piece estimates with this number.
Observed throughput is about 8,411 nodes/s, under concurrent diagnostic load.

No full BB784 lower bound or new Lean acceptance fact is claimed.
