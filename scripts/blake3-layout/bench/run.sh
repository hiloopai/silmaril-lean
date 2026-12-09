#!/usr/bin/env bash
# Reproduce the recorded BLAKE3 page-layout benchmark. Usage:
#   bash scripts/blake3-layout/bench/run.sh ELF OUT_DIR [TRIALS]
# ELF is the pinned SQLite producer output (tools/hdd-sqlite/build.sh). Shared library modules are
# built first and not timed. Results are JSON Lines in OUT_DIR/*.jsonl; summarize them with
#   python3 -I scripts/blake3-layout/bench/summarize.py OUT_DIR/*.jsonl
set -euo pipefail

if [[ $# -lt 2 ]]; then
    echo "Usage: $0 ELF OUT_DIR [TRIALS]" >&2
    exit 2
fi
elf=$1
out=$2
trials=${3:-3}
repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)
cd "$repo"
mkdir -p "$out"
bench=(lake env python3 -I scripts/blake3-layout/bench/bench.py)

# Shared prerequisites (not timed).
lake build Silmaril.Crypto.Blake3.Layout.Thms Silmaril.Machine.HDD.Pages.Thms \
    Silmaril.Crypto.Blake3.Page.Include.Elab Silmaril.Machine.HDD.Thms

# Small synthetic inputs: seeded random bytes, an uneven size.
python3 -I -c "import random,sys; r=random.Random(7); sys.stdout.buffer.write(bytes(r.getrandbits(8) for _ in range(100*1024+123)))" \
    > "$out/random-100k.bin"

# A. The HDD grouping (32 KiB leaf modules, fanout 4), every layout and proof mode; root-only
#    rebuilds; the HDD File bridge for the staged mode; the existing loader as a baseline.
"${bench[@]}" --input "$elf" --label sqlite --out "$out/work" --trials "$trials" --jobs 20 \
    --modes staged,staged-serial,direct --root-only --hdd --baseline > "$out/a-main.jsonl"
# A'. 4 KiB pages written as four 1 KiB literals (the page and the hash are unchanged).
"${bench[@]}" --input "$elf" --label sqlite --out "$out/work" --trials "$trials" --jobs 20 \
    --layouts 4096 --modes staged --literal-bytes 1024 > "$out/a-literal.jsonl"
# B. A smaller process budget for the staged mode.
"${bench[@]}" --input "$elf" --label sqlite --out "$out/work" --trials "$trials" --jobs 8 \
    --modes staged > "$out/b-jobs8.jsonl"
# C. Module grouping sweep (certificate batches stay at 32 KiB).
"${bench[@]}" --input "$elf" --label sqlite --out "$out/work" --trials "$trials" --jobs 20 \
    --modes staged --leaf-bytes 131072,524288,2097152 --batch-bytes 32768 > "$out/c-grouping.jsonl"
# E. A smaller input with the HDD grouping.
"${bench[@]}" --input "$out/random-100k.bin" --label random-100k --out "$out/work" --trials "$trials" \
    --jobs 20 --modes staged,staged-serial,direct --baseline > "$out/e-small.jsonl"
# F. Supplements: the staged mode without the bridge at the HDD grouping; flatter and other
#    groupings; one module with intra-process threads.
"${bench[@]}" --input "$elf" --label sqlite --out "$out/work" --trials "$trials" --jobs 20 \
    --modes staged > "$out/f-staged.jsonl"
"${bench[@]}" --input "$elf" --label sqlite --out "$out/work" --trials "$trials" --jobs 20 \
    --modes staged --leaf-bytes 65536,131072,262144 --fanout 16 --batch-bytes 32768 > "$out/f-fanout16.jsonl"
"${bench[@]}" --input "$elf" --label sqlite --out "$out/work" --trials "$trials" --jobs 20 \
    --modes staged --leaf-bytes 65536,262144 --batch-bytes 32768 > "$out/f-grouping.jsonl"
"${bench[@]}" --input "$elf" --label sqlite --out "$out/work" --trials 2 --jobs 1 --threads 20 \
    --layouts 4096 --modes staged --leaf-bytes 2097152 --batch-bytes 32768 > "$out/f-threads.jsonl"
"${bench[@]}" --input "$elf" --label sqlite --out "$out/work" --trials "$trials" --jobs 20 \
    --modes staged-serial --leaf-bytes 131072 --fanout 16 --batch-bytes 32768 > "$out/f-serial128.jsonl"
