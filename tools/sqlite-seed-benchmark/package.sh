#!/usr/bin/env bash
# Stage only Lake build trees of the dependencies in the checked lockfile.
set -euo pipefail
mode=$1
archive=$2
packages=$(jq -r '.packages[] | [.name, .rev, (.subDir // ".")] | @tsv' lake-manifest.json)
builds=()
allowed=()
while IFS=$'\t' read -r package revision subdir; do
  checkout=".lake/packages/$package"
  test "$(git -c safe.directory="$PWD/$checkout" -C "$checkout" rev-parse HEAD)" = "$revision"
  if [[ "$subdir" != . ]]; then
    checkout="$checkout/$subdir"
  fi
  build="$checkout/.lake/build"
  allowed+=("$build")
  if [[ "$mode" == pack && -d "$build" ]]; then
    test -z "$(find "$build" ! -type d ! -type f -print -quit)"
    builds+=("$build")
  fi
done <<< "$packages"

case "$mode" in
  pack)
    test "${#builds[@]}" -gt 0
    printf 'Seed package build trees \n%s\n' "${builds[@]}"
    tar -I 'zstd -3 -T4' -cf "$archive" -- "${builds[@]}"
    stat -c 'Seed archive size %s bytes' "$archive"
    ;;
  restore)
    # The authenticated archive is produced by the pack arm. Match every
    # member against the pinned package roots before materializing it.
    python3 - "$archive" "${allowed[@]}" <<'PY'
import subprocess
import sys
from pathlib import PurePosixPath

archive, *allowed = sys.argv[1:]
members = subprocess.check_output(["tar", "--zstd", "-tf", archive], text=True).splitlines()
if not members:
    raise SystemExit("empty dependency archive")
for name in members:
    path = PurePosixPath(name)
    if path.is_absolute() or ".." in path.parts:
        raise SystemExit("unsafe dependency archive path")
    if not any(str(path) == root or str(path).startswith(root + "/") for root in allowed):
        raise SystemExit("dependency archive includes a path outside the locked packages")
PY
    test ! -e .lake/build
    tar --zstd --extract --keep-old-files --no-same-owner --file "$archive"
    test ! -e .lake/build
    ;;
  *) exit 2 ;;
esac
