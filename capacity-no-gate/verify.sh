#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 1 ]]; then
  printf 'Usage: lake env bash capacity-no-gate/verify.sh NEW_OUTPUT_DIRECTORY\n' >&2
  exit 2
fi

here=$(cd -- "$(dirname -- "$0")" && pwd -P)
if [[ -e "$1" ]]; then
  printf 'Choose a fresh output directory: %s\n' "$1" >&2
  exit 2
fi
if ! [[ -v LEAN_PATH ]]; then
  printf 'Run with the root Lean import environment, for example lake env.\n' >&2
  exit 2
fi
version=$(lean --version)
case "$version" in
  "Lean (version 4.35.0,"*"commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc,"*) ;;
  *) printf 'Unexpected Lean version: %s\n' "$version" >&2; exit 2 ;;
esac
printf '%s\n' "$version"

mkdir -p -- "$1/IntrinsicCapacity"
out=$(cd -- "$1" && pwd -P)
export LEAN_PATH="$out:$LEAN_PATH"
export LEAN_NUM_THREADS=1
for name in CapacityMetric CapacityWeakCut CapacityWeakRate CapacityWeakSeparator \
    CapacityNoGate CapacityNoGateExample; do
  path="IntrinsicCapacity/$name"
  lean --trust=0 -j1 -DwarningAsError=true -DmaxHeartbeats=4000000 --root="$here/src" \
    -o "$out/$path.olean" "$here/src/$path.lean"
done
