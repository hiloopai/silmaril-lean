#!/usr/bin/env bash
# The recorded AArch64 vector files match their pins (no Docker, nothing is built or run).
#
#   bash tools/aarch64-difftest/check-vectors.sh
#
# Two files in data/aarch64/difftest/: vectors.native.txt (the cases) and fixtures.native.txt
# (the fixture runs).
# 1. Each file has the sha256 in data/aarch64/difftest/SHA256SUMS (both lines, and no other)
#    and in `rawSha256` of its Lean replay: Silmaril/Machine/AArch64/Difftest/Defs.lean for the
#    cases, Silmaril/Machine/AArch64/Difftest/Runs/Defs.lean for the runs (Lake does not rebuild
#    a module when a file it reads with include_str changes; a new pin there forces the rebuild).
# 2. For each source the file was made from, the file's header line `# sha256 <file>: <hex>`
#    equals the sha256 of tools/aarch64-difftest/<file>: cases.txt, driver.c and gen.py for the
#    cases; runs.txt, fixtures/pinned/words.txt, driver.c and gen.py for the runs.
# 3. Each file passes `gen.py check-smoke` (its lines are those of cases.txt and runs.txt,
#    each by the result rule), so a line's start state is the one its source asks for.
#
# Prints `ok`, or each failing item and exits 1. Paths are relative to the repository root.
set -euo pipefail
cd "$(dirname "$0")/../.."
data=data/aarch64/difftest
sha() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1"; else shasum -a 256 "$1"; fi |
    cut -d' ' -f1
}
status=0
# check FILE DEFS SOURCE...: the sha256 pins of one vector file and its header's source pins.
check() {
  local file=$1 defs=$2 have src pinned actual
  shift 2
  have=$(sha "$file")
  if ! grep -qxF "$have  $file" "$data/SHA256SUMS"; then
    echo "error: $file does not match $data/SHA256SUMS" >&2
    status=1
  fi
  if ! grep -qx "def rawSha256 : String := \"$have\"" "$defs"; then
    echo "error: $file has sha256 $have, which rawSha256 in $defs does not pin" >&2
    status=1
  fi
  for src in "$@"; do
    pinned=$(sed -n "s|^# sha256 ${src//./\\.}: \([0-9a-f]\{64\}\)\$|\1|p" "$file")
    actual=$(sha "tools/aarch64-difftest/$src")
    if [ "$pinned" != "$actual" ]; then
      echo "error: tools/aarch64-difftest/$src has sha256 $actual, $file pins '${pinned}'" >&2
      status=1
    fi
  done
}
check "$data/vectors.native.txt" Silmaril/Machine/AArch64/Difftest/Defs.lean \
  cases.txt driver.c gen.py
check "$data/fixtures.native.txt" Silmaril/Machine/AArch64/Difftest/Runs/Defs.lean \
  runs.txt fixtures/pinned/words.txt driver.c gen.py
for file in "$data/vectors.native.txt" "$data/fixtures.native.txt"; do
  if ! python3 -I tools/aarch64-difftest/gen.py check-smoke "$file" \
    --cases tools/aarch64-difftest/cases.txt --runs tools/aarch64-difftest/runs.txt \
    --words tools/aarch64-difftest/fixtures/pinned/words.txt >/dev/null; then
    echo "error: $file fails gen.py check-smoke" >&2
    status=1
  fi
done
# The two lines and nothing else, sorted by name as `sha256sum` prints them.
if [ "$(cut -d' ' -f3 "$data/SHA256SUMS")" != \
  "$(printf '%s\n' "$data/fixtures.native.txt" "$data/vectors.native.txt")" ]; then
  echo "error: $data/SHA256SUMS must list fixtures.native.txt, then vectors.native.txt" >&2
  status=1
fi
if [ "$status" -eq 0 ]; then echo ok; fi
exit "$status"
