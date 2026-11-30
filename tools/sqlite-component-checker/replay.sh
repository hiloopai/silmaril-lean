#!/usr/bin/env bash
set -euo pipefail

if (( $# != 2 )); then
    echo "Usage: replay.sh COMPLETED_COMPONENT_REPLAY NEW_OUTPUT_DIRECTORY" >&2
    exit 2
fi
tool=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$tool/../.." && pwd)
output=$2
PYTHONPATH="$root/tools/sqlite-call-components" python3 -B "$tool/prepare.py" "$1" "$output"
output=$(cd -- "$output" && pwd)
cd -- "$root"
lake build --wfail +Silmaril.Formats.Dasl.CallComponent.Compact.Thms +Silmaril.Formats.Dasl.CallComponent.Examples
lake env lean -DwarningAsError=true -DautoImplicit=false --run \
    "$root/tools/sqlite-call-components/ValueWire.lean" --verify "$output"/fixture/*.value.json
check=(lake env lean -DwarningAsError=true -DautoImplicit=false --run "$tool/Check.lean")
for suite in fixture one-byte-varint inventory; do
    "${check[@]}" "$output/$suite/graph.canonical.json" "$output/$suite/plan.json"
done
"${check[@]}" "$output/fixture/changed-label.graph.json" "$output/fixture/changed-label.plan.json"
