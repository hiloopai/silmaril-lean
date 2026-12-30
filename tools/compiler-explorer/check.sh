#!/usr/bin/env bash
# The compiler explorer, end to end (`make compiler-explorer-check`; CI runs it through `make check`
# whenever `cexplorer-export` or `CompilesToExamples` is in scope):
#   tools/compiler-explorer/check.sh [OUT]          (OUT defaults to .lake/compiler-explorer)
# 1. build the Lean modules and the exporter;
# 2. check the field-cast conversion runtime against compiled x86-64 LP64 C;
# 3. regenerate the manifests and fail if they differ from the committed ones;
# 4. `verify` every manifest: run the exporter and record its result (fails when a named proof
#    is not evidence: missing, another statement, other axioms);
# 5. fail unless the statuses are examples/compiler-explorer/expected-status.txt;
# 6. replay the kernel on the evidence modules (`replay.sh`, leanchecker);
# The Make target also runs the database and view tests.
# Docker is not needed: the builds and listings are committed (fixtures.py build|listings).
set -euo pipefail
cd "$(dirname "$0")/../.."
LAKE="${LAKE:-lake}"
PYTHON="${PYTHON:-python3}"
out="${1:-.lake/compiler-explorer}"
mkdir -p "$out"
source tools/compiler-explorer/field-cast-runtime/check.sh
build_start=$SECONDS
"$LAKE" build --wfail cexplorer-export Silmaril.Compiler.Explorer.Det.Thms \
  Silmaril.Project.Shapes.CompilesTo.Explorer.Thms CompilesToExamples.Explorer.Builds \
  CompilesToExamples.Explorer.Code CompilesToExamples.Explorer.Rows CompilesToExamples.Explorer.Decompiled \
  CompilesToExamples.Explorer.C2C.Runs CompilesToExamples.Explorer.TypeError CompilesToExamples.Explorer.Blocks \
  CompilesToExamples.Explorer.C2C.Elaborates \
  CompilesToExamples.Explorer.Compact.Core \
  CompilesToExamples.CompactLayout.Checks \
  Silmaril.Compiler.Explorer.Text.Thms "${field_cast_targets[@]}"
# Full checks already resolved this workspace. Only the four `lake env`
# launches below can share that setup, never the strict build above.
if [[ -n ${SILMARIL_FIXTURE_ENV:-} ]]; then
  export SILMARIL_EXPLORER_LAKE="$LAKE"
  LAKE="$PWD/tools/compiler-explorer/fixture-lake.sh"
fi
regen="$(mktemp -d)"
workers=()
join_workers() {
  local pid status=0
  for pid in "${workers[@]}"; do
    wait "$pid" || status=$?
  done
  workers=()
  return "$status"
}
cleanup() {
  local status=$?
  # Join every outstanding check, even after a foreground failure.
  join_workers || status=1
  rm -rf "$regen"
  trap - EXIT
  exit "$status"
}
trap cleanup EXIT
# Replay reads the completed build; manifest/exporter checks and temporary negative
# fixtures do not modify its oleans. Keep all bounded workers and join their verdict.
foreground_start=$SECONDS
# Replay outlasts export in wide checks. Allow two more simultaneous imports
# only there; leave explicit limits and validation to replay.sh.
(
  if [[ -n ${SILMARIL_FIXTURE_ENV:-} && ${CHECK_JOBS:-} =~ ^[1-9][0-9]*$ && $CHECK_JOBS -ge 8 ]]; then
    export LEAN_REPLAY_JOBS=${LEAN_REPLAY_JOBS-6}
  fi
  LAKE="$LAKE" exec tools/compiler-explorer/replay.sh
) &
workers+=("$!")
# Both probes have private scratch directories. Run them in one lane alongside
# replay and export; neither reads the generated manifests or database.
(
  check_field_cast
  (printf 'explorer-check field_cast_s=%d\n' "$((SECONDS-foreground_start))" >&2) || :
  "$LAKE" env "$PYTHON" -I tools/compiler-explorer/tests/test_replay.py
) &
workers+=("$!")
"$PYTHON" -I tools/compiler-explorer/fixtures.py manifests --out "$regen" > /dev/null
"$PYTHON" -I tools/compiler-explorer/fixtures.py rows --check
"$PYTHON" -I tools/compiler-explorer/fixtures.py stages --check
if ! diff -r "$regen" examples/compiler-explorer/manifests > /dev/null; then
  diff -r "$regen" examples/compiler-explorer/manifests | head -20 >&2
  echo "error: the committed manifests are not what fixtures.py writes" >&2
  exit 1
fi
rm -f "$out/explorer.sqlite"
verify_start=$SECONDS
LAKE="$LAKE" "$PYTHON" -I tools/compiler-explorer/cexplorer.py verify "$out/explorer.sqlite" \
  examples/compiler-explorer/manifests/*.json
verify_end=$SECONDS
"$PYTHON" -I tools/compiler-explorer/cexplorer.py status "$out/explorer.sqlite" > "$out/status.txt"
if ! diff -u examples/compiler-explorer/expected-status.txt "$out/status.txt"; then
  echo "error: the statuses differ from examples/compiler-explorer/expected-status.txt" >&2
  exit 1
fi
join_start=$SECONDS
join_workers
join_end=$SECONDS
# Isolate a broken diagnostic pipe from the verdict and cleanup.
(printf '\nexplorer-check build_s=%d foreground_s=%d verify_s=%d join_s=%d\n' \
  "$((foreground_start-build_start))" "$((join_start-foreground_start))" \
  "$((verify_end-verify_start))" "$((join_end-join_start))" >&2) || :
echo "compiler explorer: ok ($(grep -c ' proved ' "$out/status.txt") proved obligations)"
