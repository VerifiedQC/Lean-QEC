# Completed depth-6 diagnostic sample

Root 0 splits into 12,791 jobs at depth 6. The predetermined sample was indices
63*j for j=0..199, split into four groups (stride 252, phases 0/63/126/189,
50 items each), each with a 1,000,000-node allowance.

All 200 completed and accepted; zero exhausted the allowance. Total observed
nodes: 9,463,761. Mean: 47,318.805; median: 33,583; maximum: 501,372 at index
6,300. The next largest were index 7,938 (262,451), 5,355 (243,897), 630
(232,881), and 4,473 (186,506). sample-summary.json lists the top ten.

The four group processes exited 0 in 309/312/263/335 seconds respectively,
concurrently with each other and the original root-0 search. These durations
are not isolated throughput measurements. This deterministic sample provides
no bound on the largest unsampled job, no statistical confidence interval,
and no proof of full-root exclusion. Console acceptance has not been turned
into Lean worker facts. Depth 6 remains a candidate for the full run.

summarize.py validates exact index coverage/order/no duplicates, group exit
status, command parameters, receipt/source/driver hashes and computes statistics
only over completed observations. Re-run it with Python from any directory.
The native executable is ignored; its hash and build commands are in build.json.
Dependency reuse and fresh-entry compilation are explicitly recorded there.
The initial input and build/run drivers were committed before execution.
