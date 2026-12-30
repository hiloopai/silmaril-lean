#!/usr/bin/env bash
# Run under one lake env for an explicit list (no descendant discovery).
# Each module gets a fresh kernel process. Only opt in to parallel replay
# for independent, already built modules.
set -euo pipefail
jobs=1
if [[ ${1-} == --parallel ]]; then
  shift
  # In wide checks the independent SQLite lists (6–14 modules) fit in
  # one or two waves. Keep the four-import cap on smaller runs.
  jobs=4
  if [[ ${CHECK_JOBS:-} =~ ^[1-9][0-9]*$ && $CHECK_JOBS -ge 8 ]]; then
    jobs=8
  fi
  case ${LEAN_REPLAY_JOBS:-} in
    0*|*[!0-9]*) echo 'LEAN_REPLAY_JOBS must be a positive integer' >&2; exit 2 ;;
    1|2|3|4|5|6|7) if (( LEAN_REPLAY_JOBS < jobs )); then jobs=$LEAN_REPLAY_JOBS; fi ;;
  esac
fi
flags=()
if [[ ${1-} == -DautoImplicit=false ]]; then
  flags+=("$1")
  shift
fi
if (( $# == 0 )); then
  echo 'missing replay modules' >&2
  exit 2
fi
driver="$(dirname "$0")/Replay.lean"
if (( jobs == 1 )); then
  for module do
    SILMARIL_REPLAY_MODULE="$module" lean "${flags[@]}" -DwarningAsError=true "$driver"
  done
  exit 0
fi

# Keep output in argument order. Join the whole batch before cleanup even
# on failure; never start a later batch after a rejected module.
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS-1}
logs=$(mktemp -d)
trap 'wait; rm -rf "$logs"' EXIT
while (( $# )); do
  pids=()
  for ((i=0; i<jobs && $#; i++)); do
    SILMARIL_REPLAY_MODULE="$1" lean "${flags[@]}" -DwarningAsError=true "$driver" \
      >"$logs/$i.out" 2>"$logs/$i.err" &
    pids+=("$!")
    shift
  done
  for i in "${!pids[@]}"; do
    status=0
    wait "${pids[i]}" || status=$?
    cat "$logs/$i.out"
    cat "$logs/$i.err" >&2
    if (( status )); then exit "$status"; fi
  done
done
