#!/usr/bin/env bash
# Run under lake env, or set LEAN_PATH to a build tree with Lean 4.30.0.
# This compiles ONLY the three lightweight modules; no Mathlib import.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
cache=${1:-"$root/.lake/bb784"}
mkdir -p "$cache/lib"
cache=$(cd "$cache" && pwd)
export LEAN_PATH="$cache/lib:${LEAN_PATH:-}"
prefix=$(lean --print-prefix)
bb=LeanQEC/Stabilizer/Examples/BB
mkdir -p "$cache/lib/$bb"
objs=()
for mod in LeanQEC/Stabilizer/GrowthSearchKernel "$bb/BB784Data" "$bb/BB784Leaf"; do
  name=${mod##*/}
  "$prefix/bin/lean" --root="$root" -o "$cache/lib/$mod.olean" -c "$cache/$name.c" "$root/$mod.lean"
  "$prefix/bin/leanc" -DLEAN_EXPORTING -O3 -c "$cache/$name.c" -o "$cache/$name.o"
  objs+=("$cache/$name.o")
done
case $(uname -s) in
  Darwin) ext=dylib ;;
  Linux) ext=so ;;
  *) echo "Unsupported shared library platform" >&2; exit 1 ;;
esac
"$prefix/bin/leanc" -shared -o "$cache/slim.$ext" "${objs[@]}" -lLake
"$prefix/bin/lean" --load-dynlib="$cache/slim.$ext" "$root/$bb/BB784LeafTests.lean"
