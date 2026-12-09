#!/usr/bin/env bash
# Opt-in differential check of Silmaril.Parse.EcmaScript (see README.md).
#
#   tests/parse/ecmascript-differential/run.sh [--update]
#
# Needs node/npm (the cross-test devcontainer pins Node 24.10.0), git and
# network access for the first run. Downloads go to $ECMASCRIPT_DIFF_DIR
# (default .lake/ecmascript-differential), never into the source tree.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../../.." && pwd)"
work="${ECMASCRIPT_DIFF_DIR:-$root/.lake/ecmascript-differential}"
lake="${LAKE:-lake}"
mkdir -p "$work"

# 1. The pinned oracle: npm ci against the committed lockfile (integrity-checked).
mkdir -p "$work/oracle"
cp "$here/package.json" "$here/package-lock.json" "$work/oracle/"
if ! cmp -s "$here/package-lock.json" "$work/oracle/.installed-lock" 2>/dev/null; then
  (cd "$work/oracle" && npm ci --ignore-scripts --no-audit --no-fund --loglevel=error)
  cp "$here/package-lock.json" "$work/oracle/.installed-lock"
fi
export ACORN_DIR="$work/oracle"

# 2. Test262 at the pinned commit, only the configured directories.
commit="$(node -e 'console.log(require(process.argv[1]).test262.commit)' "$here/config.json")"
repo="$(node -e 'console.log(require(process.argv[1]).test262.repository)' "$here/config.json")"
dirs="$(node -e 'console.log(require(process.argv[1]).test262.directories.join(" "))' "$here/config.json")"
t262="$work/test262"
if [ ! -d "$t262/.git" ]; then
  git init -q "$t262"
  git -C "$t262" remote add origin "$repo"
fi
if [ "$(git -C "$t262" rev-parse -q --verify HEAD 2>/dev/null || true)" != "$commit" ]; then
  git -C "$t262" fetch -q --depth 1 --filter=blob:none origin "$commit"
  git -C "$t262" checkout -q --detach "$commit"
fi
# shellcheck disable=SC2086
git -C "$t262" sparse-checkout set --no-cone $dirs
test "$(git -C "$t262" rev-parse HEAD)" = "$commit"

# 3. Normalizer goldens, acorn side.
node "$here/harness.mjs" selftest

# 4. Corpus, Lean verdicts, report.
node "$here/harness.mjs" prepare "$work" "$t262"
(cd "$root" && "$lake" build Silmaril.Parse.EcmaScript.Defs Silmaril.Parse.EcmaScript.Sexp.Defs >/dev/null)
(cd "$root" && "$lake" env lean --run "$here/Driver.lean" "$work/corpus.bin" "$work/lean.out")
node "$here/harness.mjs" report "$work" "$@"
