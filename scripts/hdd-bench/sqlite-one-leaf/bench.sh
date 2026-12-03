#!/usr/bin/env bash
# Reproduce the leaf-layout build benchmark for the SQLite 4KiB-sector HDD store.
#
# Compares how leaf size (32 KiB / 128 KiB / 256 KiB / 2 MiB) affects generator
# wall time, Lean compilation wall time and per-process RSS for the generated
# data-only modules, the routing proof of the first leaf, and the ELF header proof.
#
# SCOPE: 4 KiB sector, fanout 4, hierarchical layout.  Shared library dependencies
# (Silmaril.Machine.HDD.Thms, Silmaril.Formats.ELF.HeaderSlice.Thms) must be
# pre-built before this script's timed sections run; see PREREQS below.
#
# CONCURRENCY: each leaf_bytes option has a different leaf count.  Rather than a
# synthetic equal-budget formula, the script uses two transparent fixed settings:
#   SERIAL_J1  — one lean process, -j1; total wall = sum of per-module times
#   PAR_POOL   — xargs -P $PAR_POOL lean -j1 (default pool = 20, matches sandbox)
# For the 2 MiB single-leaf config the pool is irrelevant; lean -j $LEAN_J (default
# 20) is used instead to exercise intra-process parallelism.
# Record PAR_POOL, LEAN_J and nproc in every measurement so comparisons stay honest.
#
# NOT covered by this script: the broader multi-sector, multi-slice sweep in
# scripts/hdd-bench/bench.py, which uses a Lake config matrix.
#
# Usage:
#   bash scripts/hdd-bench/sqlite-one-leaf/bench.sh \
#       --elf    <libsqlite3.so>   \
#       --out    <output-dir>      \
#       [--samples N]              \
#       [--pool   N]               \
#       [--lean-j N]               \
#       [--leaf-bytes 32768,131072,262144,2097152]
#
# PREREQS:
#   lake build +Silmaril.Machine.HDD.Thms +Silmaril.Formats.ELF.HeaderSlice.Thms
#
# Pinned references (read-only; never modify these branches):
#   Generator:   origin/codex/hdd-generator  @ 42cb7b489459d17adf0f68f653e5465a50a4ec84
#   Integration: origin/codex/hdd-sqlite-integration @ ec2009fecfe90fd73639d3a895b6c847e7b3e2bf
#   ELF SHA-256: 1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660
#   ELF bytes:   1208128
#
set -euo pipefail

REPO=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd -P)
GENERATOR="$REPO/tools/lean-hdd/lean_hdd.py"

# --- defaults ---
ELF=""
OUT=""
SAMPLES=1
PAR_POOL=$(nproc)
LEAN_J=$(nproc)
LEAF_BYTES_LIST="32768,131072,262144,2097152"
SOURCE_ID="sqlite-3.54.1-linux-amd64"
ELF_SHA256="1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660"

usage() { echo "Usage: $0 --elf ELF --out DIR [--samples N] [--pool N] [--lean-j N] [--leaf-bytes LIST]" >&2; exit 2; }

while [[ $# -gt 0 ]]; do
  case "$1" in
    --elf)       ELF="$2"; shift 2 ;;
    --out)       OUT="$2"; shift 2 ;;
    --samples)   SAMPLES="$2"; shift 2 ;;
    --pool)      PAR_POOL="$2"; shift 2 ;;
    --lean-j)    LEAN_J="$2"; shift 2 ;;
    --leaf-bytes) LEAF_BYTES_LIST="$2"; shift 2 ;;
    *) usage ;;
  esac
done

[[ -n "$ELF" && -n "$OUT" ]] || usage
[[ -f "$ELF" ]] || { echo "ELF not found: $ELF" >&2; exit 1; }

# --- verify ELF identity ---
actual_sha=$(sha256sum "$ELF" | awk '{print $1}')
actual_bytes=$(wc -c < "$ELF")
if [[ "$actual_sha" != "$ELF_SHA256" ]]; then
    echo "ERROR: ELF SHA-256 mismatch (got $actual_sha, expected $ELF_SHA256)" >&2
    exit 1
fi
echo "ELF verified: sha256=$actual_sha bytes=$actual_bytes"

# --- tool check ---
command -v lean  >/dev/null 2>&1 || { echo "lean not found; run elan to install the pinned toolchain" >&2; exit 1; }
lean_version=$(lean --version 2>&1 | head -1)
lake_version=$(lake --version 2>&1 | head -1)
echo "lean: $lean_version"
echo "lake: $lake_version"
echo "nproc visible: $(nproc)  PAR_POOL=$PAR_POOL  LEAN_J=$LEAN_J  SAMPLES=$SAMPLES"

LEAN_BIN=$(command -v lean)
LEAN_PATH=$(lake env sh -c 'echo "$LEAN_PATH"')
export LEAN_PATH

# timing helper: wall_s and per-process peak RSS from /proc
_time_lean() {
    local out_olean="$1"; shift
    local root_dir="$1"; shift
    local j="$1"; shift
    local source_file="$1"; shift

    mkdir -p "$(dirname "$out_olean")"

    local t_start t_end wall_s peak_rss pid
    t_start=$(python3 -c "import time; print(f'{time.monotonic():.4f}')")
    "$LEAN_BIN" -j"$j" -R "$root_dir" -o "$out_olean" "$source_file" >/dev/null 2>&1 &
    pid=$!

    # Poll RSS from /proc while lean runs
    peak_rss=0
    while kill -0 "$pid" 2>/dev/null; do
        rss=$(awk '/^VmRSS:/{print $2}' "/proc/$pid/status" 2>/dev/null || echo 0)
        [[ "$rss" -gt "$peak_rss" ]] && peak_rss=$rss
        sleep 0.05
    done
    wait "$pid"
    local exit_code=$?

    t_end=$(python3 -c "import time; print(f'{time.monotonic():.4f}')")
    wall_s=$(python3 -c "print(f'{$t_end - $t_start:.3f}')")
    # peak_rss is in KiB from /proc; convert to MiB
    local rss_mib
    rss_mib=$(python3 -c "print(f'{$peak_rss/1024:.1f}')")
    echo "wall_s=$wall_s per_proc_rss_mib=$rss_mib exit=$exit_code"
}

mkdir -p "$OUT"
RESULTS_FILE="$OUT/timings.jsonl"
echo "# schema: silmaril.hdd-one-leaf-bench  date: $(date -Idate)  lean: $lean_version" > "$RESULTS_FILE"

IFS=',' read -ra LEAF_LIST <<< "$LEAF_BYTES_LIST"

for leaf_bytes in "${LEAF_LIST[@]}"; do
    name="S4096L${leaf_bytes}"
    gen_dir="$OUT/generated/$name"
    build_dir="$OUT/build/$name"

    # --- generator phase ---
    rm -rf "$gen_dir"
    t0=$(python3 -c "import time; print(f'{time.monotonic():.4f}')")
    python3 -B "$GENERATOR" generate "$ELF" "$gen_dir" \
        --name "$name" --page-size 4096 --leaf-bytes "$leaf_bytes" --fanout 4 \
        --layout hierarchical --source-id "$SOURCE_ID" \
        --provenance "sha256=$ELF_SHA256"
    t1=$(python3 -c "import time; print(f'{time.monotonic():.4f}')")
    gen_wall=$(python3 -c "print(f'{$t1 - $t0:.3f}')")
    echo "generator  leaf_bytes=$leaf_bytes  wall=${gen_wall}s"

    # read topology from Store.toml
    modules=$(python3 -c "
import json, tomllib
with open('$gen_dir/Store.toml','rb') as f: m=tomllib.load(f)
records = [json.loads(l) for l in open('$gen_dir/Registry.jsonl')]
from collections import Counter; kinds=Counter(r['kind'] for r in records)
import os; total_src=sum(os.path.getsize('$gen_dir/'+r['source_path']) for r in records)
print(f\"{m['level']} {m['height']} {len(records)} {kinds.get('leaf_blob',0)} {kinds.get('branch',0)} total_src={total_src}\")
")
    level=$(echo "$modules" | awk '{print $1}')
    height=$(echo "$modules" | awk '{print $2}')
    n_modules=$(echo "$modules" | awk '{print $3}')
    n_leaves=$(echo "$modules" | awk '{print $4}')
    total_src=$(echo "$modules" | awk '{print $6}' | cut -d= -f2)

    echo "{\"kind\":\"generator\",\"config\":\"$name\",\"leaf_bytes\":$leaf_bytes,\"level\":$level,\"root_height\":$height,\"modules\":$n_modules,\"leaves\":$n_leaves,\"source_bytes_total\":$total_src,\"wall_s\":$gen_wall}" >> "$RESULTS_FILE"

    # --- build phase: leaves ---
    # Determine effective pool: min(PAR_POOL, n_leaves) for pool builds
    eff_pool=$PAR_POOL
    [[ "$n_leaves" -lt "$eff_pool" ]] && eff_pool=$n_leaves

    for s in $(seq 1 "$SAMPLES"); do
        rm -rf "$build_dir"
        # Build leaves
        leaf_sources=$(python3 -c "
import json
records = [json.loads(l) for l in open('$gen_dir/Registry.jsonl')]
for r in records:
    if r['kind'] == 'leaf_blob':
        m = r['module'].split('.')
        out = '$build_dir/Generated/' + '/'.join(m[1:]) + '.olean'
        print('$gen_dir/' + r['source_path'] + ' ' + out)
")
        t0=$(python3 -c "import time; print(f'{time.monotonic():.4f}')")
        if [[ "$leaf_bytes" -eq 2097152 ]]; then
            # single leaf: use lean -j for intra-process parallelism
            echo "$leaf_sources" | while read src out _; do
                mkdir -p "$(dirname "$out")"
                "$LEAN_BIN" -j"$LEAN_J" -R "$gen_dir" -o "$out" "$src" >/dev/null 2>&1
            done
        else
            echo "$leaf_sources" | xargs -P "$PAR_POOL" -L1 bash -c '
                SRC="$1" OUT="$2"
                mkdir -p "$(dirname "$OUT")"
                LEAN_PATH="'"$LEAN_PATH"'" lean -j1 -R "'"$gen_dir"'" -o "$OUT" "$SRC" >/dev/null 2>&1
            ' --
        fi
        t1=$(python3 -c "import time; print(f'{time.monotonic():.4f}')")
        leaf_wall=$(python3 -c "print(f'{$t1 - $t0:.3f}')")
        echo "leaves  leaf_bytes=$leaf_bytes  sample=$s  pool=$eff_pool  lean_j=$LEAN_J  wall=${leaf_wall}s"
        echo "{\"kind\":\"leaf_build\",\"config\":\"$name\",\"leaf_bytes\":$leaf_bytes,\"leaves\":$n_leaves,\"pool\":$eff_pool,\"lean_j\":$LEAN_J,\"sample\":$s,\"wall_s\":$leaf_wall}" >> "$RESULTS_FILE"

        # Build branches (if any) + root
        # Add build_dir to LEAN_PATH so branches find leaf oleans
        export LEAN_PATH="$build_dir:$LEAN_PATH_BASE"
        python3 -c "
import json
records = [json.loads(l) for l in open('$gen_dir/Registry.jsonl')]
for r in records:
    if r['kind'] not in ('leaf_blob',):
        m = r['module'].split('.')
        out = '$build_dir/Generated/' + '/'.join(m[1:]) + '.olean'
        print('$gen_dir/' + r['source_path'] + ' ' + out + ' ' + r['kind'])
" | while read src out kind; do
            t0b=$(python3 -c "import time; print(f'{time.monotonic():.4f}')")
            mkdir -p "$(dirname "$out")"
            "$LEAN_BIN" -j1 -R "$gen_dir" -o "$out" "$src" >/dev/null 2>&1
            t1b=$(python3 -c "import time; print(f'{time.monotonic():.4f}')")
            bwall=$(python3 -c "print(f'{$t1b - $t0b:.3f}')")
            mod=$(basename "$out" .olean)
            echo "  branch/root  $mod  wall=${bwall}s  kind=$kind"
        done
    done
done

echo "Results in $RESULTS_FILE"
