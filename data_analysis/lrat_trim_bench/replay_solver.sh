#!/bin/sh
# Fake sat.solver for Lean's bv_decide: instead of solving, install the precomputed LRAT proof
# $REPLAY_LRAT as the proof output. Refuses to run if the CNF Lean generated differs from $REPLAY_CNF,
# since the proof would then be for a different formula.
cnf="$1"; out="$2"
cmp -s "$cnf" "$REPLAY_CNF" || { echo "CNF MISMATCH" >&2; exit 1; }
cp "$REPLAY_LRAT" "$out"
echo "s UNSATISFIABLE"
