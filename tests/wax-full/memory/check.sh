#!/bin/sh
# Check the memory-lane fixtures against the reference compiler.
# Usage: check.sh path/to/wax-linux-x86_64 path/to/wasm-tools
#   memory.wax must compile and validate (its golden bytes are printed by
#   ../encode/golden.py); every reject/*.wax must be rejected.
set -eu
wax=$1 wasm_tools=$2
dir=$(dirname "$0")
python3 -I "$dir/../encode/golden.py" "$wax" "$wasm_tools" "$dir/memory.wax" > /dev/null
echo "accepted and valid: memory.wax"
status=0
for f in "$dir"/reject/*.wax; do
  if "$wax" -X custom-descriptors "$f" -f wasm -o /dev/null > /dev/null 2>&1; then
    echo "ACCEPTED (expected a rejection): $f"; status=1
  else
    echo "rejected: $(basename "$f")"
  fi
done
exit $status
