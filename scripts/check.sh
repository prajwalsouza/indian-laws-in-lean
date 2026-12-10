#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
lean_bin="${LEAN:-lean}"
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
printf 'Checking shared uncertainty proofs\n'
"$lean_bin" -o "$build/UncertaintyMatrix.olean" support/UncertaintyMatrix.lean
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
for file in models/*.lean; do
  printf 'Checking %s\n' "$file"
  "$lean_bin" "$file"
done
printf 'All seven checked models compiled.\n'
