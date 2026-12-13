#!/usr/bin/env bash
# Replay using a fresh checkout with the pinned Lake dependencies.
# BB784_JOBS=1 (default) through 4 controls concurrent search elaborations.
set -euo pipefail
cd "$(dirname "$0")/../.."
cache="$PWD/.lake/bb784"
export LEAN_NUM_THREADS=1
scripts/growth/build_bb784_leaves.sh "$cache"
case $(uname -s) in
  Darwin) ext=dylib ;;
  Linux) ext=so ;;
  *) exit 1 ;;
esac
LEAN_PATH="$cache/lib" python3 scripts/growth/run_bb784.py \
  --lib "$cache/lib" --dynlib "$cache/slim.$ext" --receipts "$cache/results" \
  --leaves-only -j "${BB784_JOBS:-1}"
# Check compiler output independently before importing any leaf results.
scripts/growth/build_bb784_leaves.sh "$cache/rebuilt"
verify=(--lib "$cache/lib" --receipts "$cache/results" --dynlib "$cache/slim.$ext"
        --independent "$cache/rebuilt")
python3 scripts/growth/audit_bb784_run.py "${verify[@]}" > "$cache/audit.json"
lake env python3 scripts/growth/assemble_bb784.py "${verify[@]}"
