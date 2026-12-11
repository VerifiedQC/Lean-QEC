# BB72 and BB144 distance certification

This work connects the existing SAT/LRAT lower-bound backend to a common sector
contract and adds explicit, independently checkable upper witnesses. It does not
implement or import the structure-aware search in arXiv:2612.06857. That backend
can later supply the same `SectorLowerBound` contract.

## Contracts

`DistanceCertificate.SectorLowerBound Hcheck Hstab d` quantifies over all vectors
in `ker Hcheck` but outside `rowSpace Hstab`. `css_lower_bound` requires the
contract in both sectors. It uses the existing `MWK_ge` and CSS distance bridge.

`SectorWitness` contains a logical vector `v` and a dual vector `y`, with:

- `Hcheck v = 0`;
- `Hstab y = 0`;
- `y · v = 1`, proving `v` is outside `rowSpace Hstab`;
- `weight(v) = d`.

An exact-distance theorem combines both lower bounds with one matching witness.
The witness check does not assume that an imported kernel basis is complete.

## Concrete inputs

The existing BB matrices, bit encodings, and selected row indices are unchanged.
Long index tables use array lookup to avoid expensive function-vector evaluation. Coordinates are
zero-based and bit `i` is coordinate `i` (`BitVec_to_vec`).

| Instance | Logical support | Dual witness (hex) |
|---|---|---|
| BB72 | 47, 53, 56, 59, 65, 68 | `0x8850000229f3` |
| BB144 | 14, 20, 21, 23, 25, 80, 87, 89, 91, 93, 98, 99 | `0x2092090002092090` |

The supports were found using randomized Gaussian elimination on the existing
kernel vectors, then checked against both check matrices. Their discovery
procedure is untrusted; the concrete Lean witness obligations are authoritative.

The two admitted BB144 kernel-rank proofs are replaced with explicit identity
minors: selected columns of each 78-row basis form the identity matrix, checked
by native reduction; `Matrix.rank_submatrix_le` supplies the rank bound. The check-matrix rank lower bounds use explicit right inverses, checked against
the existing selected-row bit matrices, instead of expanding a rank SAT query.
`BitVecMatrix_flatten_matrix` connects those bit matrices back to the original
matrices. BB144 lower-bound LRAT certificates are generated from the
repository's existing CNFs with the pinned Lean toolchain's CaDiCal, trimmed with
Lean's LRAT trimmer, and replayed by `bv_check` against the actual theorem goals.
A CNF solver result alone is not accepted as the distance theorem.

## Reproduction

Use the repository's pinned `lean-toolchain` and `lake-manifest.json`. Fetch Git
LFS objects before running the proof build; the BB144 LRAT files are large.
The Lake configuration reserves a 256 MiB thread stack for large reflected
proof terms; BB144 elaborates sequentially to avoid concurrent certificate
replay. The main process stack also needs 64 MiB (65520 KiB on macOS);
set it with `ulimit` before building, as CI does. Direct `lake env lean`
invocations should also pass `-s262144`.

```sh
git lfs pull
ulimit -s 65520
lake exe cache get
lake build LeanQEC.Stabilizer.Examples.BB.BB72Distance
lake build LeanQEC.Stabilizer.Examples.BB.BB144Distance
lake env lean -s262144 scripts/CheckDistanceAxioms.lean
```

For a replay independent of cached example `.olean` files, build dependencies,
then invoke Lean directly on `BB72.lean` and `BB144.lean`. Their upper-witness files
can likewise be directly checked after the imports have been built.

To regenerate a BB144 certificate (run separately for `x` and `z`):

```sh
cadical --lrat bv_decide_queries/BB144_z_dist.cnf /tmp/BB144_z.raw.lrat
lake env lean --run scripts/TrimLRAT.lean /tmp/BB144_z.raw.lrat \
  LeanQEC/Stabilizer/Examples/BB/BB144_z_distance.lrat
```

CaDiCaL returns exit status 20 on UNSAT. The source-side `bv_check` replay is
required after regeneration; it detects a mismatched certificate or formula.

## Scope and trust

The exported equalities concern the existing code-distance definition, not
circuit fault distance, decoder runtime, threshold, or logical error rate. They
do not claim a new optimal code or a performance advantage over the paper.

The final assumption audit checks for `sorryAx`. Finite concrete witness, identity-minor and
orthogonality checks use the repository's `native_decide` convention; native
reduction/compiler trust is part of this result. In this pinned Lean release,
`#print axioms` lists generated native-evaluation axioms as well as the standard
axioms; this is not a claim of standard-axioms-only verification. SAT solver code and witness
search are outside the logical trust boundary because their outputs are checked.
The precise assumptions and validation results are recorded with the PR.

## Validation and artifact size

Both exact-distance modules passed on the pinned toolchain: BB72 has distance
6 and BB144 has distance 12, for both binary and quantum stabilizer definitions.
The combined assumption audit passed with no `sorryAx`; its output is archived
in `bb-distance-assumptions.txt`. A deliberately false BB72 witness pairing was
rejected. These checks do not implement the paper’s structure-aware search.

The checked BB144 module is large (about 3.4 GiB of `.olean` output). On the
pinned macOS toolchain, importing BB72 before it produced a “failed to read file” import error;
importing BB144 first succeeded. The audit preserves that working import order.
The LRAT files and generated build artifacts therefore require substantial
disk and memory; this is not yet a compact certificate backend. The dedicated
Linux CI job reserves 8 GiB of swap in addition to runner memory and records
peak memory via `/usr/bin/time -v`; the proof obligations are unchanged.
