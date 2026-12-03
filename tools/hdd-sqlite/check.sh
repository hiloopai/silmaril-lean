#!/usr/bin/env bash
# Rebuild twice in clean directories and check the committed ELF candidate.
set -euo pipefail

tool=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

bash "$tool/build.sh" "$work/first"
bash "$tool/build.sh" "$work/second"
cmp "$work/first/libsqlite3.so" "$work/second/libsqlite3.so"

for run in first second; do
    python3 -I -W error "$tool/elf_metadata.py" \
        "$work/$run/libsqlite3.so" "$work/$run/elf-header.readelf.txt" > "$work/$run.json"
    diff -u "$tool/pilot.elf.json" "$work/$run.json"
done
echo 'Both clean builds match each other and the pinned SQLite HDD ELF candidate.'
