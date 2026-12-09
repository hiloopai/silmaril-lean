#!/usr/bin/env bash
# Opt-in conformance check of Silmaril.Parse.Html.Browser against the pinned
# WPT html5lib tree-construction fixtures (see README.md).
#
#   tests/parse/html-browser-conformance/run.sh [--update]
#
# Needs git and network access for the first run. Downloads go to
# $HTML_BROWSER_CONFORMANCE_DIR (default .lake/html-browser-conformance).
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../../.." && pwd)"
work="${HTML_BROWSER_CONFORMANCE_DIR:-$root/.lake/html-browser-conformance}"
lake="${LAKE:-lake}"
repo="https://github.com/web-platform-tests/wpt.git"
commit="82a2575035700f90c46bdb9cbea4db20a53ac150"
dir="html/syntax/parsing/resources"
mkdir -p "$work"

wpt="$work/wpt"
if [ ! -d "$wpt/.git" ]; then
  git init -q "$wpt"
  git -C "$wpt" remote add origin "$repo"
fi
if [ "$(git -C "$wpt" rev-parse -q --verify HEAD 2>/dev/null || true)" != "$commit" ]; then
  git -C "$wpt" fetch -q --depth 1 --filter=blob:none origin "$commit"
  git -C "$wpt" sparse-checkout set --no-cone "$dir"
  git -C "$wpt" checkout -q --detach "$commit"
fi
test "$(git -C "$wpt" rev-parse HEAD)" = "$commit"

(cd "$root" && "$lake" build Silmaril.Parse.Html.Browser.Conformance.Defs >/dev/null)
status=0
(cd "$root" && "$lake" env lean --run "$here/Driver.lean" "$wpt/$dir"/*.dat) > "$work/verdicts.txt" || status=$?

# Summary: per file and verdict, then totals; the .dat contents are hashed so a
# changed fixture shows up even at the same commit.
{
  (cd "$wpt/$dir" && cat ./*.dat | sha256sum | sed 's/ .*//; s/^/fixtures-sha256 /')
  grep -v '^  ' "$work/verdicts.txt" | sed 's/#[0-9]* / /' | sort | uniq -c |
    awk '{c=$1; $1=""; sub(/^ /,""); print $0, c}'
  grep -v '^  ' "$work/verdicts.txt" | sed 's/^[^ ]* //' | sort | uniq -c |
    awk '{c=$1; $1=""; sub(/^ /,""); print "TOTAL", $0, c}'
} > "$work/summary.txt"

if grep -q 'MISMATCH\|^[^ ]* rejected' "$work/verdicts.txt"; then
  grep -A3 'MISMATCH\|^[^ ]* rejected' "$work/verdicts.txt" >&2
  echo "error: output differs from a fixture in the supported subset" >&2
  exit 1
fi
if [ "${1:-}" = "--update" ]; then
  cp "$work/summary.txt" "$here/expected-summary.txt"
elif ! diff -u "$here/expected-summary.txt" "$work/summary.txt"; then
  echo "error: summary differs from expected-summary.txt (rerun with --update after review)" >&2
  exit 1
fi
grep '^TOTAL' "$work/summary.txt"
exit "$status"
