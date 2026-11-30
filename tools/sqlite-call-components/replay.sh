#!/usr/bin/env bash
set -euo pipefail

if (( $# < 1 || $# > 2 )); then
    echo "Usage: replay.sh NEW_OUTPUT_DIRECTORY [EXPORTER_EXECUTABLE]" >&2
    exit 2
fi
tool_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$tool_dir/../.." && pwd)
output=$1
mkdir -- "$output"
output=$(cd -- "$output" && pwd)
if (( $# == 2 )); then
    exporter=$(realpath -- "$2")
fi

python3 -B "$tool_dir/generate.py" "$tool_dir/fixtures/graph.value.json" \
    --evidence "$tool_dir/fixtures/graph.evidence.json" --with-slices --output "$output/fixture"
if (( $# == 2 )); then
    elf="$root/corpus/elf/sqlite/x86_64/libsqlite3.so"
    "$exporter" "$elf" "$output/elf-export"
    python3 -B "$tool_dir/inventory_evidence.py" "$output/elf-export/inventory.json" \
        "$output/elf-export/inventory-evidence.json" "$elf" "$output/elf-export/component-evidence.json"
    python3 -B "$tool_dir/generate.py" "$output/elf-export/inventory.json" \
        --evidence "$output/elf-export/component-evidence.json" --with-slices --output "$output/inventory"
    python3 -B "$tool_dir/generate.py" "$output/elf-export/one-byte-varint.json" \
        --with-slices --output "$output/one-byte-varint"
fi

if [[ ${WIRE:-0} == 1 ]]; then
    cd -- "$root"
    lake build --wfail +Silmaril.Formats.Dasl.Wire.Canonical.Defs
    lake env lean -DautoImplicit=false -DwarningAsError=true --run "$tool_dir/ValueWire.lean" \
        --verify "$output"/fixture/*.value.json
    if (( $# == 2 )); then
        lake env lean -DautoImplicit=false -DwarningAsError=true --run "$tool_dir/ValueWire.lean" \
            --verify "$output"/one-byte-varint/*.value.json
        lake env lean -DautoImplicit=false -DwarningAsError=true --run "$tool_dir/ValueWire.lean" \
            "$output"/inventory/*.value.json
    fi
fi
