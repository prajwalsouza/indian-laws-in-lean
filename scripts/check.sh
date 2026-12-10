#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
lean_bin="${LEAN:-lean}"
for file in models/*.lean; do
  printf 'Checking %s\n' "$file"
  "$lean_bin" "$file"
done
printf 'All seven checked models compiled.\n'
