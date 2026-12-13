# Archived root family: reflection and safe filtering

This checkpoint fixes two distinctions necessary for the eventual coverage proof:

1. The C++ canonicalizer used **translation and y reflection** for BB784. Both
   check and stabilizer row sets pass its reflection check. The 736 exported
   representatives therefore cannot be justified by translation alone.
2. Of those 736 raw representatives, six fail the half-stabilizer-overlap bound:
   original zero-based indices 2, 3, 4, 5, 6, 7. The sparse checker requires that
   invariant at entry, so the actual checked family contains **730 roots**.
   The archived filter.json already reported these counts. No old receipt is
   changed, and original indices are not silently reinterpreted as filtered ones.

## Proven facts

- GrowthSearchRootFilter proves that every root compatible with a minimum logical
  support passes rootCheck, provided each stabilizer is in S, S is in the kernel,
  and the root syndrome is correct. Hence filtering rootCheck preserves coverage
  of minimum logical supports. These two generic theorem closures use only the
  standard three axioms. A wrong syndrome is explicitly excluded by a premise.
- BB784RootSymmetry verifies simultaneous X/Z y-reflection identities with one
  new native_decide fact and composes reflection with the existing translations.
  Kernel preservation and stabilizer reflection inherit these finite facts;
  weight preservation and the pullback support-coordinate equation are algebraic.
  The direction is explicit: q is in support(move g x) iff coordinate g q is in
  support(x). Tests distinguish this from an incorrect forward support shift.
- BB784CycleRoots retains the exact archived ordered raw family, generated from
  cycles.json and matrix.txt. A single new native_decide fact checks all raw
  syndromes, the 736/730 counts, and the complete filtered-to-original index list.
  roots is defined by the Lean rootCheck filter itself; roots_valid is algebraic.
- BB784CycleCertificate proves raw-family coverage implies filtered-family
  coverage, and connects the fixed 730-root family to a conditional exact-distance
  theorem. It requires RawCovers 23 and complete sharedRoots acceptance of exactly
  that family. The older translation-only and arbitrary-root interfaces remain.

Full axiom lists are in filter.log, symmetry.log, data.log and assembly.log.
The assembly inherits earlier native facts too: it is not kernel-only.
The generator is untrusted, and no theorem yet establishes that its list contains
all needed short cycles or orbit representatives. There is no completed lower
bound here, and no new exclusion search was run.

## Validation and reproduction

Lean 4.30.0 compiled all four new modules and both test modules with exit 0.
GrowthSearchRootFilterTests covers valid roots, excess overlap, malformed
syndrome, and the theorem that an excessive-overlap root cannot lie in a minimum
logical support. BB784RootSymmetryTests covers reflection within both blocks,
translation pullback direction, rejection of the opposite direction, and combined
reflection/translation. The latter emits harmless exponentiation-threshold
warnings while kernel checking succeeds (retained in symmetry-tests.log).
Generator replay reproduced both source and mapping.json byte for byte.

```sh
python3 scripts/growth/prepare_bb784_roots.py
lake build LeanQEC.Stabilizer.GrowthSearchRootFilterTests \
  LeanQEC.Stabilizer.Examples.BB.BB784RootSymmetryTests \
  LeanQEC.Stabilizer.Examples.BB.BB784CycleCertificate
```

Recorded compilation reused the Lean-QEC-distance dependency cache from its
actual working directory to select Lean 4.30.0, with explicit --root and output
paths for the Lean-QEC-growth sources. mapping.json records input hashes and
original indices; it does not claim enumeration completeness.
