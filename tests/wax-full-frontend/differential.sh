#!/bin/bash
# Differential check of the full-layer Wax front end (Silmaril.Wasm.Wax.Full) against the
# pinned reference binary, wax 0.3.0. Fetches its inputs into $WAX_FRONTEND_WORK (default
# /tmp/wax-full-frontend); nothing bulky is stored in the repository. Run from the repository
# root. Exits non-zero on any mismatch.
set -euo pipefail

UPSTREAM_REPO=https://github.com/ocsigen/wax
UPSTREAM_SHA=a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047
BINARY_URL=$UPSTREAM_REPO/releases/download/v0.3.0/wax-linux-x86_64
BINARY_SHA256=b30db250acb3f50f38e46177120fe43de22a296fd263f8cef61681987dd7c9ed
SEED=${SEED:-1}
MUTATIONS=${MUTATIONS:-3000}
FRAGMENTS=${FRAGMENTS:-5000}

here=$(cd "$(dirname "$0")" && pwd)
work=${WAX_FRONTEND_WORK:-/tmp/wax-full-frontend}
mkdir -p "$work"

# Pinned inputs.
if [ ! -d "$work/upstream/.git" ]; then
  git init -q "$work/upstream"
  git -C "$work/upstream" fetch -q --depth 1 "$UPSTREAM_REPO" "$UPSTREAM_SHA"
  git -C "$work/upstream" checkout -q FETCH_HEAD
fi
test "$(git -C "$work/upstream" rev-parse HEAD)" = "$UPSTREAM_SHA"
if [ ! -x "$work/wax" ]; then
  curl --fail --location --silent --show-error --proto '=https' -o "$work/wax" "$BINARY_URL"
  chmod +x "$work/wax"
fi
echo "$BINARY_SHA256  $work/wax" | sha256sum --check --quiet
export WAX="$work/wax"

# Corpora: upstream .wax files, the .wax heredocs of the cram tests, and every upstream .wat
# that the binary decompiles to Wax.
rm -rf "$work/cram" "$work/decompiled" "$work/mutated" "$work/fragments"
find "$work/upstream/test" -name '*.wax' | sort > "$work/upstream.list"
python3 -I "$here/extract_cram.py" "$work/upstream/test" "$work/cram" > /dev/null
find "$work/cram" -type f | sort > "$work/cram.list"
mkdir -p "$work/decompiled"
i=0
find "$work/upstream/test" -name '*.wat' | sort | while IFS= read -r f; do
  i=$((i + 1))
  out="$work/decompiled/$(printf %04d "$i")_$(basename "$f" .wat).wax"
  timeout 10 "$WAX" "$f" -f wax -o "$out" > /dev/null 2>&1 || rm -f "$out"
done
find "$work/decompiled" -type f | sort > "$work/decompiled.list"
cat "$work/upstream.list" "$work/cram.list" "$work/decompiled.list" > "$work/base.list"

# Seeded variants: token mutations of the base corpus (parser) and lexical fragments (lexer).
python3 -I "$here/mutate.py" "$work/base.list" "$work/mutated" "$MUTATIONS" "$SEED" > /dev/null
find "$work/mutated" -type f | sort > "$work/mutated.list"
python3 -I "$here/fragments.py" "$work/fragments" "$FRAGMENTS" "$SEED" > /dev/null
find "$work/fragments" -type f | sort > "$work/fragments.list"

lake build Silmaril.Wasm.Wax.Full.Parse.Defs > /dev/null
status=0
run() {
  local mode=$1 name=$2
  "$here/oracle.sh" < "$work/$name.list" > "$work/$name.$mode.wax.txt"
  lake env lean --run "$here/Driver.lean" "$mode" < "$work/$name.list" > "$work/$name.$mode.lean.txt"
  echo -n "$name "
  python3 -I "$here/compare.py" "$mode" "$work/$name.$mode.wax.txt" "$work/$name.$mode.lean.txt" ||
    status=1
}
run parse upstream
run parse cram
run parse decompiled
run parse mutated
run lex upstream
run lex fragments
exit $status
