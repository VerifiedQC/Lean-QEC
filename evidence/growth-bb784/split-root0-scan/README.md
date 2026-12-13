# Partial depth-3 root-0 scan

Started 2026-12-11 03:08:12 UTC; manually stopped after the first 30 records
(indices 0–29) were all UNKNOWN at the per-job allowance of 1,000,000 nodes.
The in-flight next job was interrupted and has no result. This is NOT a completed
119-job scan. No completed-job node counts or distribution means are available.

The original unsplit root-0 diagnostic remains a separate running job. This scan
was stopped to use resources for enumerating deeper frontiers, following reviewer
63ebf8fd. The input, compiler logs, driver snapshot and build receipt are retained.
The driver validates archived dependency C/object hashes and the extra Split.o;
only the scan entry was freshly compiled. This is explicitly cache-reuse
execution, not a clean project rebuild or a Lean distance theorem.

summary.json is an operator stop record, not a normal driver completion receipt.
Driver/source/executable hashes were checked against build.json after stopping.
Each logged UNKNOWN states only that the allowance was insufficient; it does not
identify a logical operator or imply any result for unvisited indices.
