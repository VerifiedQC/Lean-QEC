# BB784 reproduction attempt

This reproduces the construction and a weight-24 logical witness, **not** the
paper's exact distance 24 or its exhaustive lower-bound checker.

Input: Bravyi et al.'s `BivariateBicycleCodes/decoder_setup.py`, commit
`fa77e3333d3ec44c79d8f914dd24c040d1da471b`, lines 72–75:
`l=28, m=14`, `A=x^26+y^6+y^8`, `B=y^7+x^9+x^20`.
We use `H_X=[A|B]`, `H_Z=[B^T|A^T]` with index `x*m+y` and forward shifts.
This is the published construction cited for code26 of arXiv:2612.06857v1.

The independent Python construction checks commutation and computes both ranks
as 380, giving n=784 and k=24. It enumerates the small single-block kernel of A
and then searches randomized systematic bases of ker B (fixed seed 78424).
It finds a weight-24 vector in ker H_X and a vector in ker H_Z with odd pairing.
The latter proves the former is outside rowspace H_Z, rather than merely being
a weight-24 stabilizer. The certificate is `scripts/bb784/witness.json`.

`BB784Witness.lean` verifies the logical/dual vectors directly against the
polynomial matrices using the common `SectorWitness` interface. It does not
trust Python's rank calculation or search for the upper-bound theorem.
Native evaluation is in the trust base and its generated axioms are disclosed
by `#print axioms`; this is not a standard-axioms-only proof.

Reproduce locally (Python 3.10+; no third-party Python dependency):

```sh
python3 scripts/bb784/reproduce.py
lake env lean LeanQEC/Stabilizer/Examples/BB/BB784Witness.lean
```

The BB72/BB144 certificate interface from PR #42 is a prerequisite. No CI run is
required: GitHub's Lean Action CI workflow was disabled at the user's request.

## Remaining gap

A weight-24 witness proves only an upper bound. To reproduce the paper's exact
result requires a sound, complete exclusion of nontrivial logical vectors below
24 in both sectors. The current work has not produced or run such a checker.
The paper reports a structure-aware search, whereas PR #42 used existing SAT
certificates; those are different algorithms. Turning off CI removes a hosting
constraint but does not remove this mathematical/computational gap. No author
checker or certificate was imported, and no claimed runtime comparison is made.

## Local validation

The complete Lean file passed, including CSS commutation and
`BB784_distance_le_24`; neither printed theorem depends on `sorryAx`.
The assumption list is archived in `docs/bb784-assumptions.txt`. An independent
negative check replacing the dual vector by zero failed at `pairing_one`, as
expected. The numerical dimension k=24 is checked in Python, not yet a Lean
rank theorem. No claim of a lower bound 24 is made.
