# Two-basepoint coverage and composed transport

`BB784NormalizedCycles.covers_two_basepoints` proves that every nonzero BB784_Z
kernel vector with support cardinality below 30 can be translated so its support
contains a trace in `cyclesAt 0` or `cyclesAt 392`.

The translation is chosen from the first bit of the previously constructed
chordless cycle. `BB784Basepoint.shift_base` checks 784 explicit coordinate
equalities with kernel `decide`. Matrix preservation for the whole translation
is derived by iteration from the existing x_rows and y_rows facts; no matrix
identity is recomputed. The inverse column/check equivalences transport the
cycle and its shared-check restriction. Enumeration completeness is applied to
the transported cycle directly; no ordering equivariance of lists is needed.

The support direction uses the established mem_support_move: a new bit b is in
the moved support precisely when coordinate g b is in the original support.

`BB784ComposedCertificate` introduces a separate transport indexed by G × G,
applying move g1 and then move g2. Kernel, weight and stabilizer-reflection
properties compose algebraically. The original BB784CycleCertificate.RawCovers
and its distance theorem are unchanged.

`BB784RootMatching.BaseMatches` states the remaining finite matching condition:
for every trace from either basepoint, there exist a symmetry g and a raw root a
with empty forbidden set, such that coordinate g maps each chosen root bit into
the trace. This permits root containment rather than equality, accommodating the
enumerator's superfamily. `rawCovers23` derives composed coverage from BaseMatches.
The new final conditional distance theorem requires BOTH BaseMatches and all
730 filtered roots being accepted.

**Neither premise has been discharged.** There is still no BB784 distance lower
bound theorem without these hypotheses. No concrete enumeration run or matching
acceptance is reported in this checkpoint.

No new native facts were introduced. The coordinate normalization is std3;
normalized coverage and the structural matching bridge inherit only the three
old incidence/table facts plus the two translation generator facts. The final
conditional theorem additionally inherits the previously disclosed CSS, upper
witness, basis, reflection and root-data native dependencies. Exact closures are
in verified-basepoint-coverage.log.

## Reproduction

```sh
lake build LeanQEC.Stabilizer.Examples.BB.BB784BasepointTests LeanQEC.Stabilizer.Examples.BB.BB784RootMatching
```

Use Lean 4.30.0. Tests cover the block boundary, last coordinate, the asymmetric
pullback direction, and the order of two composed coordinate maps.
