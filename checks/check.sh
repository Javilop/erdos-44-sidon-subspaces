#!/usr/bin/env bash
# Execute from any directory. Keep both generated logs and altered test inputs out of the sources.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for script in binary/check binary/stability affine/check; do
  file="$script"
  if [[ $file != *stability ]]; then file="$file"s; fi
  python3 -B "$script.py" > "$tmp/test"
  diff -u "$file.txt" "$tmp/test"
  cat "$tmp/test"
done
python3 -IB windows.py
echo 'The archived outputs and the window checks passed.'
