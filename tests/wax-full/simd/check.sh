#!/bin/sh
# Check the SIMD value-lane fixtures against the reference compiler.
# Usage: check.sh path/to/wax-linux-x86_64 path/to/wasm-tools
#   ops.wax and extra.wax must compile and validate (their golden bytes are
#   printed by ../encode/golden.py); every reject/*.wax must be rejected; every
#   upstream-crash/*.wax must still crash the reference encoder (an upstream
#   limitation the lane reports as an error instead).
set -eu
wax=$1 wasm_tools=$2
dir=$(dirname "$0")
for f in ops extra; do
  python3 -I "$dir/../encode/golden.py" "$wax" "$wasm_tools" "$dir/$f.wax" > /dev/null
  echo "accepted and valid: $f.wax"
done
status=0
for f in "$dir"/reject/*.wax; do
  if "$wax" "$f" -f wasm -o /dev/null > /dev/null 2>&1; then
    echo "ACCEPTED (expected a rejection): $f"; status=1
  else
    echo "rejected: $(basename "$f")"
  fi
done
for f in "$dir"/upstream-crash/*.wax; do
  if "$wax" "$f" -f wasm -o /dev/null 2>&1 | grep -q "Assertion failed"; then
    echo "upstream encoder assertion: $(basename "$f")"
  else
    echo "NO LONGER CRASHES upstream: $f"; status=1
  fi
done
exit $status
