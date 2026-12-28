#!/usr/bin/env bash
# Run under one lake env for an explicit list (no descendant discovery).
# Keep a fresh kernel process per module and stop at the first failure.
set -euo pipefail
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
for module do
  SILMARIL_REPLAY_MODULE="$module" lean "${flags[@]}" -DwarningAsError=true "$driver"
done
