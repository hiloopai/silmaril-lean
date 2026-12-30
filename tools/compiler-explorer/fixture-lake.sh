#!/usr/bin/env bash
# Adapt the Explorer's LAKE hooks without putting the host-side drivers in
# Lake's environment. Keep the caller's Lake for any nested invocations.
set -euo pipefail
export LAKE="${SILMARIL_EXPLORER_LAKE:?}"
unset SILMARIL_EXPLORER_LAKE
if [[ ${1:-} != env ]]; then
  exec "$LAKE" "$@"
fi
shift
exec python3 -IS tools/fixture-env.py "$@"
