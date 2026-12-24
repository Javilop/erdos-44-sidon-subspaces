#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
mkdir -p logs
lean --version | grep -F 'version 4.36.0'
lake build SidonWindows 2>&1 | tee logs/build.txt
LEAN_PATH="$(lake env printenv LEAN_PATH)"
test -n "$LEAN_PATH"
export LEAN_PATH
python3 -IB -u verify.py
leanchecker -v --fresh Audit 2>&1 | tee logs/replay.txt
grep -Fxq 'replaying Audit with --fresh' logs/replay.txt
echo 'Fresh replay passed for Audit and its imports.'
