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
#   SERIAL (j1) — one lean process, -j1; total wall = sum of per-module times
#   PARALLEL     — xargs -P $PAR_POOL, each process lean -j1 (default pool = nproc)
# For the 2 MiB single-leaf config the pool is irrelevant; lean -j $LEAN_J (default
# nproc) is used instead to exercise intra-process parallelism.
# Record PAR_POOL, LEAN_J and nproc in every measurement so comparisons stay honest.
#
# NOT covered: the broader multi-sector, multi-slice sweep in scripts/hdd-bench/bench.py.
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
#   cd <repo> && lake build +Silmaril.Machine.HDD.Thms +Silmaril.Formats.ELF.HeaderSlice.Thms
#
# Pinned references (read-only; never modify these branches):
#   Generator:   origin/codex/hdd-generator  @ 42cb7b489459d17adf0f68f653e5465a50a4ec84
#   Integration: origin/codex/hdd-sqlite-integration @ ec2009fecfe90fd73639d3a895b6c847e7b3e2bf
#   ELF SHA-256: 1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660
#   ELF bytes:   1208128
#
set -euo pipefail

REPO=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd -P)
# Default generator location (on origin/codex/hdd-generator branch).
# Override with --generator if the script is not checked out on that branch.
GENERATOR_DEFAULT="$REPO/tools/lean-hdd/lean_hdd.py"

# --- defaults ---
ELF=""
OUT=""
SAMPLES=3
PAR_POOL=$(nproc)
LEAN_J=$(nproc)
LEAF_BYTES_LIST="32768,131072,262144,2097152"
SOURCE_ID="sqlite-3.54.1-linux-amd64"
ELF_SHA256="1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660"
ELF_BYTES=1208128
GENERATOR_OVERRIDE=""

usage() {
  cat >&2 <<'USAGE'
Usage: bench.sh --elf ELF --out DIR [options]
  --elf ELF          path to the pinned libsqlite3.so
  --out DIR          output directory for oleans, proof sources, timings.jsonl
  --samples N        parallel-build repetitions per config (default: 3)
  --pool N           xargs -P pool for parallel leaf builds (default: nproc)
  --lean-j N         lean -j for intra-process threads; used for 2 MiB single-leaf (default: nproc)
  --leaf-bytes LIST  comma-separated leaf sizes (default: 32768,131072,262144,2097152)
  --generator PATH   path to lean_hdd.py (default: tools/lean-hdd/lean_hdd.py in repo;
                     required when not on origin/codex/hdd-generator branch)
USAGE
  exit 2
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --elf)        ELF="$2";               shift 2 ;;
    --out)        OUT="$2";               shift 2 ;;
    --samples)    SAMPLES="$2";           shift 2 ;;
    --pool)       PAR_POOL="$2";          shift 2 ;;
    --lean-j)     LEAN_J="$2";            shift 2 ;;
    --leaf-bytes) LEAF_BYTES_LIST="$2";   shift 2 ;;
    --generator)  GENERATOR_OVERRIDE="$2"; shift 2 ;;
    *) usage ;;
  esac
done

# Resolve generator path: explicit override > default in repo
if [[ -n "$GENERATOR_OVERRIDE" ]]; then
  GENERATOR="$GENERATOR_OVERRIDE"
else
  GENERATOR="$GENERATOR_DEFAULT"
fi
if [[ ! -f "$GENERATOR" ]]; then
  echo "ERROR: generator not found at $GENERATOR" >&2
  echo "  On main branch, use: --generator <path-to-lean_hdd.py>" >&2
  echo "  Pinned revision: origin/codex/hdd-generator @ 42cb7b489459d17adf0f68f653e5465a50a4ec84" >&2
  exit 1
fi

[[ -n "$ELF" && -n "$OUT" ]] || usage
[[ -f "$ELF" ]] || { echo "ELF not found: $ELF" >&2; exit 1; }

# --- verify ELF identity ---
actual_sha=$(sha256sum "$ELF" | awk '{print $1}')
actual_bytes=$(wc -c < "$ELF")
if [[ "$actual_sha" != "$ELF_SHA256" ]]; then
  echo "ERROR: ELF SHA-256 mismatch (got $actual_sha, expected $ELF_SHA256)" >&2
  exit 1
fi
if [[ "$actual_bytes" -ne "$ELF_BYTES" ]]; then
  echo "ERROR: ELF size mismatch (got $actual_bytes, expected $ELF_BYTES)" >&2
  exit 1
fi
echo "ELF verified: sha256=$actual_sha bytes=$actual_bytes"

# --- locate lean (prefer the pinned toolchain via lake env) ---
if LEAN_BIN=$(cd "$REPO" && lake env which lean 2>/dev/null) && [[ -x "${LEAN_BIN:-}" ]]; then
  :
elif LEAN_BIN=$(command -v lean 2>/dev/null) && [[ -x "${LEAN_BIN:-}" ]]; then
  :
else
  echo "ERROR: lean not found; install elan: elan toolchain install leanprover/lean4:nightly-2026-11-05" >&2
  exit 1
fi
lean_version=$("$LEAN_BIN" --version 2>&1 | head -1)
lake_version=$(cd "$REPO" && lake --version 2>&1 | head -1)
echo "lean:  $lean_version"
echo "lake:  $lake_version"
echo "nproc=$(nproc)  PAR_POOL=$PAR_POOL  LEAN_J=$LEAN_J  SAMPLES=$SAMPLES"

# --- LEAN_PATH_BASE from lake env ---
# LEAN_PATH_BASE is the olean search path for pre-built library dependencies.
# It must come from the Lake project; it cannot be inherited from the shell
# environment because the shell may not have it set at all (set -u would then
# fail immediately).
echo "Deriving LEAN_PATH_BASE from lake env..."
LEAN_PATH_BASE=$(cd "$REPO" && lake env sh -c 'printf "%s" "$LEAN_PATH"')
if [[ -z "$LEAN_PATH_BASE" ]]; then
  echo "ERROR: LEAN_PATH_BASE is empty." >&2
  echo "  Ensure shared deps are built first:" >&2
  echo "    cd $REPO && lake build +Silmaril.Machine.HDD.Thms +Silmaril.Formats.ELF.HeaderSlice.Thms" >&2
  exit 1
fi
echo "LEAN_PATH_BASE: ${LEAN_PATH_BASE:0:80}..."

mkdir -p "$OUT"
RESULTS_FILE="$OUT/timings.jsonl"

# --- write JSON metadata row (the first line is a schema record, never a # comment) ---
python3 -c "
import json, sys
print(json.dumps({
    'schema': 'silmaril.hdd-one-leaf-bench',
    'schema_version': 1,
    'date': sys.argv[1],
    'lean_version': sys.argv[2],
    'lake_version': sys.argv[3],
    'nproc': int(sys.argv[4]),
    'par_pool': int(sys.argv[5]),
    'lean_j': int(sys.argv[6]),
    'samples': int(sys.argv[7]),
    'elf_sha256': sys.argv[8],
    'elf_bytes': int(sys.argv[9]),
    'cpu_note': (
        'nproc reflects kernel-visible CPUs; a container or gvisor environment '
        'may schedule fewer concurrent threads, so nproc is not a quota guarantee'
    ),
}))" \
  "$(date -Iseconds)" "$lean_version" "$lake_version" \
  "$(nproc)" "$PAR_POOL" "$LEAN_J" "$SAMPLES" \
  "$ELF_SHA256" "$ELF_BYTES" \
  > "$RESULTS_FILE"

# ---------------------------------------------------------------------------
# _time_lean: compile one Lean source; record wall + per-process peak RSS.
#
# Parameters (positional):
#   $1  kind         JSON "kind" label
#   $2  config       config name (e.g. S4096L32768)
#   $3  leaf_bytes   numeric leaf size (0 for shared/helper modules)
#   $4  j            lean -j value
#   $5  sample       sample index
#   $6  lean_path    full LEAN_PATH string for this invocation
#   $7  root_dir     lean -R root directory
#   $8  source_file  .lean source file
#   $9  out_olean    output .olean path
#   $10 extra        (optional) additional JSON fields, comma-prefixed
#
# Stderr + stdout from lean go to <out_olean>.stderr.log (never /dev/null).
# On failure: prints error + first 20 log lines to stderr; propagates exit code.
# On success: appends one JSON line to $RESULTS_FILE; prints one-line summary.
# ---------------------------------------------------------------------------
_time_lean() {
  local kind="$1" config="$2" leaf_bytes="$3" j="$4" sample="$5"
  local lean_path="$6" root_dir="$7" source_file="$8" out_olean="$9"
  local extra="${10:-}"

  rm -f "$out_olean"
  mkdir -p "$(dirname "$out_olean")"
  local log_file="${out_olean%.olean}.stderr.log"

  local t_start t_end wall_s peak_rss pid exit_code
  t_start=$(python3 -c "import time; print(f'{time.monotonic():.6f}')")

  # Run lean in background; both stdout and stderr go to the log file
  LEAN_PATH="$lean_path" "$LEAN_BIN" -j"$j" -R "$root_dir" \
      -o "$out_olean" "$source_file" >"$log_file" 2>&1 &
  pid=$!

  # Poll per-process VmRSS from /proc while lean runs
  peak_rss=0
  while kill -0 "$pid" 2>/dev/null; do
    local rss
    rss=$(awk '/^VmRSS:/{print $2}' "/proc/$pid/status" 2>/dev/null || true)
    rss="${rss:-0}"
    if [[ "$rss" -gt "$peak_rss" ]]; then peak_rss=$rss; fi
    sleep 0.05
  done

  # Collect exit code without triggering set -e
  set +e; wait "$pid"; exit_code=$?; set -e

  if [[ $exit_code -ne 0 ]]; then
    echo "ERROR: lean failed (exit $exit_code): $source_file" >&2
    echo "       log: $log_file" >&2
    if [[ -s "$log_file" ]]; then head -20 "$log_file" >&2; fi
    return $exit_code
  fi

  t_end=$(python3 -c "import time; print(f'{time.monotonic():.6f}')")
  wall_s=$(python3 -c "print(f'{$t_end - $t_start:.3f}')")
  local rss_mib
  rss_mib=$(python3 -c "print(f'{$peak_rss / 1024:.1f}')")

  printf '{"kind":"%s","config":"%s","leaf_bytes":%s,"lean_j":%s,"sample":%s,"wall_s":%s,"per_proc_peak_rss_mib":%s,"exit":0%s}\n' \
    "$kind" "$config" "$leaf_bytes" "$j" "$sample" \
    "$wall_s" "$rss_mib" "$extra" \
    >> "$RESULTS_FILE"
  echo "  $kind  config=$config  s=$sample  j=$j  wall=${wall_s}s  rss=${rss_mib}MiB"
}

# ---------------------------------------------------------------------------
# _build_quiet: build a Lean module without recording timing in RESULTS_FILE.
# Used for shared helper modules whose compilation is not part of the benchmark.
# ---------------------------------------------------------------------------
_build_quiet() {
  local lean_path="$1" root_dir="$2" source_file="$3" out_olean="$4"
  rm -f "$out_olean"
  mkdir -p "$(dirname "$out_olean")"
  local log_file="${out_olean%.olean}.stderr.log"
  if ! LEAN_PATH="$lean_path" "$LEAN_BIN" -j1 -R "$root_dir" \
       -o "$out_olean" "$source_file" >"$log_file" 2>&1; then
    echo "ERROR: build_quiet failed: $source_file (see $log_file)" >&2
    if [[ -s "$log_file" ]]; then head -20 "$log_file" >&2; fi
    exit 1
  fi
  echo "  pre-built: $(basename "$source_file")"
}

# ---------------------------------------------------------------------------
# Generate BenchHelper proof-helper sources (once; shared across all configs)
# These provide the ELF candidate struct and slice helpers used in proof phases.
# ---------------------------------------------------------------------------
PROOF_SRC="$OUT/proof-src"
PROOF_BUILD="$OUT/proof-build"
mkdir -p "$PROOF_SRC/BenchHelper" "$PROOF_BUILD"

cat > "$PROOF_SRC/BenchHelper/Reader.lean" <<'LEANEOF'
import Silmaril.Machine.HDD.Defs

namespace BenchHelper
open Silmaril.Machine.HDD

def slice {pageLog : Nat} (file : File pageLog) (offset width : Nat) : Option Nat :=
  if offset + width ≤ file.byteLength then
    some ((file.readRange offset width).read 0 width)
  else none

def byteAt {pageLog : Nat} (file : File pageLog) (offset : Nat) : Option (BitVec 8) :=
  if offset < file.byteLength then some (file.readByte offset).toBitVec else none

def leafSlice {pageLog height : Nat} (tree : Tree pageLog height)
    (base offset width : Nat) : Option Nat :=
  if base ≤ offset ∧ offset + width ≤ base + capacity pageLog height then
    some ((tree.readRange (offset - base) width).read 0 width)
  else none

end BenchHelper
LEANEOF

# Hardcoded for the pinned SQLite 3.54.1 Linux amd64 ELF
# (sha256: 1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660)
cat > "$PROOF_SRC/BenchHelper/Candidate.lean" <<'LEANEOF'
import Silmaril.Formats.ELF.Types

namespace BenchHelper

def candidate : Silmaril.Formats.ELF.Header where
  osABI            := 0
  abiVersion       := 0
  fileType         := 3
  machine          := 62
  version          := 1
  entry            := 0
  programOffset    := 64
  sectionOffset    := 1206272
  flags            := 0
  headerSize       := 64
  programEntrySize := 56
  programCount     := 8
  sectionEntrySize := 64
  sectionCount     := 29
  sectionNameIndex := 28

end BenchHelper
LEANEOF

echo "Pre-building BenchHelper modules (not timed)..."
_build_quiet "$LEAN_PATH_BASE"           "$PROOF_SRC" "$PROOF_SRC/BenchHelper/Reader.lean"    "$PROOF_BUILD/BenchHelper/Reader.olean"
_build_quiet "$PROOF_BUILD:$LEAN_PATH_BASE" "$PROOF_SRC" "$PROOF_SRC/BenchHelper/Candidate.lean" "$PROOF_BUILD/BenchHelper/Candidate.olean"

# ---------------------------------------------------------------------------
# Main benchmark loop
# ---------------------------------------------------------------------------
IFS=',' read -ra LEAF_LIST <<< "$LEAF_BYTES_LIST"

for leaf_bytes in "${LEAF_LIST[@]}"; do
  name="S4096L${leaf_bytes}"
  gen_dir="$OUT/generated/$name"
  build_dir="$OUT/build/$name"

  echo ""
  echo "======================================================="
  echo "Config: $name  (leaf_bytes=$leaf_bytes)"
  echo "======================================================="

  # ----- Generator phase -----
  rm -rf "$gen_dir"
  t_gen_start=$(python3 -c "import time; print(f'{time.monotonic():.6f}')")
  python3 -B "$GENERATOR" generate "$ELF" "$gen_dir" \
      --name "$name" \
      --page-size 4096 \
      --leaf-bytes "$leaf_bytes" \
      --fanout 4 \
      --layout hierarchical \
      --source-id "$SOURCE_ID" \
      --provenance "sha256=$ELF_SHA256"
  t_gen_end=$(python3 -c "import time; print(f'{time.monotonic():.6f}')")
  gen_wall=$(python3 -c "print(f'{$t_gen_end - $t_gen_start:.3f}')")

  # Read topology from generated registry
  topo_json=$(python3 -c "
import json, tomllib, os
with open('$gen_dir/Store.toml','rb') as f:
    m = tomllib.load(f)
records = [json.loads(l) for l in open('$gen_dir/Registry.jsonl')]
n_leaf   = sum(1 for r in records if r['kind'] == 'leaf_blob')
n_branch = sum(1 for r in records if r['kind'] == 'branch')
n_total  = len(records)
src_total = sum(os.path.getsize('$gen_dir/' + r['source_path']) for r in records)
height   = m.get('height', -1)
print(f'{n_total} {n_leaf} {n_branch} {src_total} {height}')
")
  n_total=$(echo "$topo_json"  | awk '{print $1}')
  n_leaf=$(echo "$topo_json"   | awk '{print $2}')
  n_branch=$(echo "$topo_json" | awk '{print $3}')
  src_total=$(echo "$topo_json"| awk '{print $4}')
  height=$(echo "$topo_json"   | awk '{print $5}')

  echo "  topology: modules=$n_total leaves=$n_leaf branches=$n_branch root_height=$height src_bytes=$src_total"

  printf '{"kind":"generator","config":"%s","leaf_bytes":%s,"modules":%s,"leaves":%s,"branches":%s,"root_height":%s,"source_bytes_total":%s,"wall_s":%s}\n' \
    "$name" "$leaf_bytes" "$n_total" "$n_leaf" "$n_branch" "$height" "$src_total" "$gen_wall" \
    >> "$RESULTS_FILE"
  echo "  generator  wall=${gen_wall}s"

  # Build stable pair lists: leaf sources and non-leaf sources in registry order
  LEAF_PAIRS="$gen_dir/.bench-leaf-pairs"
  python3 -c "
import json
records = [json.loads(l) for l in open('$gen_dir/Registry.jsonl')]
for r in records:
    if r['kind'] == 'leaf_blob':
        m_parts = r['module'].split('.')
        out = '$build_dir/' + '/'.join(m_parts) + '.olean'
        print('$gen_dir/' + r['source_path'] + '|' + out)
" > "$LEAF_PAIRS"

  NONLEAF_PAIRS="$gen_dir/.bench-nonleaf-pairs"
  python3 -c "
import json
records = [json.loads(l) for l in open('$gen_dir/Registry.jsonl')]
for r in records:
    if r['kind'] not in ('leaf_blob',):
        m_parts = r['module'].split('.')
        out = '$build_dir/' + '/'.join(m_parts) + '.olean'
        print('$gen_dir/' + r['source_path'] + '|' + out + '|' + r['kind'])
" > "$NONLEAF_PAIRS"

  # ----- SERIAL leaf build (sample 1 — per-leaf wall + RSS via _time_lean) -----
  echo "  --- Serial leaf build (sample 1, per-leaf timing + RSS) ---"
  rm -rf "$build_dir"
  leaf_lp="$build_dir:$LEAN_PATH_BASE"
  leaf_idx=0
  serial_total_wall=0
  serial_peak_rss=0
  while IFS='|' read -r src out; do
    _time_lean "leaf_serial" "$name" "$leaf_bytes" 1 1 \
      "$leaf_lp" "$gen_dir" "$src" "$out" \
      ",\"leaf_idx\":$leaf_idx"
    # accumulate totals from the last RESULTS_FILE record
    last=$(python3 -c "
import json
with open('$RESULTS_FILE') as f:
    for line in f: last = line
d = json.loads(last)
print(d['wall_s'], d['per_proc_peak_rss_mib'])
")
    lw=$(echo "$last" | awk '{print $1}')
    lr=$(echo "$last" | awk '{print $2}')
    serial_total_wall=$(python3 -c "print(f'{$serial_total_wall + $lw:.3f}')")
    if python3 -c "exit(0 if $lr > $serial_peak_rss else 1)" 2>/dev/null; then
      serial_peak_rss=$lr
    fi
    leaf_idx=$((leaf_idx + 1))
  done < "$LEAF_PAIRS"

  serial_mean=$(python3 -c "print(f'{$serial_total_wall / max($leaf_idx, 1):.3f}')")
  printf '{"kind":"leaf_serial_summary","config":"%s","leaf_bytes":%s,"leaves":%s,"total_wall_s":%s,"mean_wall_s":%s,"per_proc_peak_rss_mib":%s,"sample":1}\n' \
    "$name" "$leaf_bytes" "$leaf_idx" "$serial_total_wall" "$serial_mean" "$serial_peak_rss" \
    >> "$RESULTS_FILE"
  echo "  leaf_serial_summary  config=$name  leaves=$leaf_idx  total=${serial_total_wall}s  mean=${serial_mean}s  rss=${serial_peak_rss}MiB"

  # ----- PARALLEL leaf builds (SAMPLES samples; wall time only) -----
  echo "  --- Parallel leaf builds ($SAMPLES samples) ---"

  # Determine effective pool and lean -j per process
  eff_pool=$PAR_POOL
  if [[ "$n_leaf" -lt "$eff_pool" ]]; then eff_pool=$n_leaf; fi
  if [[ "$leaf_bytes" -eq 2097152 ]]; then
    lean_j_par=$LEAN_J   # single leaf: use intra-process threads
  else
    lean_j_par=1
  fi

  # Write a stable worker script per config (paths are hard-coded via heredoc)
  # so xargs -P spawns independent processes without subshell variable inheritance.
  LEAF_WORKER="$gen_dir/.bench-leaf-worker.sh"
  LEAF_LP="${build_dir}:${LEAN_PATH_BASE}"
  cat > "$LEAF_WORKER" <<SHEOF
#!/bin/bash
set -euo pipefail
IFS='|' read -r SRC OUT <<< "\$1"
mkdir -p "\$(dirname "\$OUT")"
LEAN_PATH="${LEAF_LP}" "${LEAN_BIN}" -j${lean_j_par} -R "${gen_dir}" -o "\$OUT" "\$SRC" >"\${OUT%.olean}.stderr.log" 2>&1
SHEOF
  chmod +x "$LEAF_WORKER"

  for s in $(seq 1 "$SAMPLES"); do
    rm -rf "$build_dir"

    t_par_start=$(python3 -c "import time; print(f'{time.monotonic():.6f}')")

    if [[ "$n_leaf" -eq 0 ]]; then
      echo "  (no leaves; skipping parallel phase)"
    elif [[ "$leaf_bytes" -eq 2097152 ]]; then
      # Single leaf, run directly (pool not applicable)
      while IFS='|' read -r src out; do
        mkdir -p "$(dirname "$out")"
        LEAN_PATH="$LEAF_LP" "$LEAN_BIN" \
          -j"$lean_j_par" -R "$gen_dir" -o "$out" "$src" \
          >"${out%.olean}.stderr.log" 2>&1
      done < "$LEAF_PAIRS"
    else
      xargs -P "$eff_pool" -L1 bash "$LEAF_WORKER" < "$LEAF_PAIRS" || {
        echo "ERROR: parallel leaf build failed for config=$name sample=$s" >&2
        exit 1
      }
    fi

    t_par_end=$(python3 -c "import time; print(f'{time.monotonic():.6f}')")
    par_wall=$(python3 -c "print(f'{$t_par_end - $t_par_start:.3f}')")

    printf '{"kind":"leaf_parallel","config":"%s","leaf_bytes":%s,"leaves":%s,"pool":%s,"lean_j":%s,"sample":%s,"wall_s":%s,"rss_note":"see leaf_serial record for per-process RSS"}\n' \
      "$name" "$leaf_bytes" "$n_leaf" "$eff_pool" "$lean_j_par" "$s" "$par_wall" \
      >> "$RESULTS_FILE"
    echo "  leaf_parallel  config=$name  s=$s  pool=$eff_pool  j=$lean_j_par  wall=${par_wall}s"
  done

  # ----- Branch + root build (sequential, registry order, after last parallel sample) -----
  # The last parallel build left leaf oleans in build_dir; branches find them via LEAN_PATH.
  echo "  --- Branch + root build (sequential, registry order) ---"
  BRANCH_LP="$build_dir:$LEAN_PATH_BASE"
  while IFS='|' read -r src out kind; do
    _time_lean "branch_root" "$name" "$leaf_bytes" 1 1 \
      "$BRANCH_LP" "$gen_dir" "$src" "$out" \
      ",\"module_kind\":\"$kind\""
  done < "$NONLEAF_PAIRS"

  # ----- Proof phases -----
  mkdir -p "$PROOF_SRC/$name"
  PROOF_LP="$PROOF_BUILD:$build_dir:$LEAN_PATH_BASE"

  # Header proof: imports BenchHelper helpers + generated root + HeaderSlice.Thms
  # then runs decide +kernel to verify all fixed ELF64 LE header fields.
  cat > "$PROOF_SRC/$name/Header.lean" <<LEANEOF
import BenchHelper.Candidate
import BenchHelper.Reader
import Generated.LeanHdd.${name}
import Silmaril.Formats.ELF.HeaderSlice.Thms

open Silmaril.Formats.ELF
open Generated.LeanHdd.${name} (file)

/-- File length matches the pinned ELF. -/
theorem byteLength_eq : file.byteLength = ${ELF_BYTES} := rfl

/-- All fixed ELF64 LE header fields match the candidate; exercises routing proofs. -/
theorem candidate_checked :
    HeaderSlice.check (BenchHelper.slice file) file.byteLength BenchHelper.candidate = true := by
  decide +kernel
LEANEOF

  # FirstLeaf proof: imports only the first leaf olean; proves ELF magic bytes.
  cat > "$PROOF_SRC/$name/FirstLeaf.lean" <<LEANEOF
import BenchHelper.Reader
import Generated.LeanHdd.${name}.Leaf_00000000

open Generated.LeanHdd.${name}.Leaf_00000000 (tree)

/-- ELF magic 0x7f 'E' 'L' 'F' is readable from the first leaf alone. -/
theorem elf_magic : BenchHelper.leafSlice tree 0 0 4 = some 0x464c457f := by decide +kernel
LEANEOF

  # Import check files: minimal import + #check to measure olean deserialization time.
  cat > "$PROOF_SRC/$name/ImportRoot.lean" <<LEANEOF
import Generated.LeanHdd.${name}
#check @Generated.LeanHdd.${name}.file
LEANEOF

  cat > "$PROOF_SRC/$name/ImportLeaf.lean" <<LEANEOF
import Generated.LeanHdd.${name}.Leaf_00000000
#check @Generated.LeanHdd.${name}.Leaf_00000000.tree
LEANEOF

  echo "  --- Header proof build ---"
  _time_lean "header_proof" "$name" "$leaf_bytes" 1 1 \
    "$PROOF_LP" "$PROOF_SRC" \
    "$PROOF_SRC/$name/Header.lean" \
    "$PROOF_BUILD/$name/Header.olean" \
    ",\"tactic\":\"decide +kernel\""

  echo "  --- FirstLeaf proof build ---"
  _time_lean "firstleaf_proof" "$name" "$leaf_bytes" 1 1 \
    "$PROOF_LP" "$PROOF_SRC" \
    "$PROOF_SRC/$name/FirstLeaf.lean" \
    "$PROOF_BUILD/$name/FirstLeaf.olean" \
    ",\"tactic\":\"decide +kernel\""

  echo "  --- Import timing: root (fresh process, OS cache warm) ---"
  _time_lean "import_root" "$name" "$leaf_bytes" 1 1 \
    "$build_dir:$LEAN_PATH_BASE" "$PROOF_SRC" \
    "$PROOF_SRC/$name/ImportRoot.lean" \
    "$PROOF_BUILD/$name/ImportRoot.olean" \
    ",\"cache\":\"os_warm\""

  echo "  --- Import timing: first leaf (fresh process, OS cache warm) ---"
  _time_lean "import_leaf" "$name" "$leaf_bytes" 1 1 \
    "$build_dir:$LEAN_PATH_BASE" "$PROOF_SRC" \
    "$PROOF_SRC/$name/ImportLeaf.lean" \
    "$PROOF_BUILD/$name/ImportLeaf.olean" \
    ",\"cache\":\"os_warm\""

done  # for leaf_bytes

# ---------------------------------------------------------------------------
# Smoke check: all lines valid JSON; at least one olean per config
# ---------------------------------------------------------------------------
echo ""
echo "=== Smoke check ==="

bad_lines=0
line_no=0
while IFS= read -r line; do
  line_no=$((line_no + 1))
  if ! python3 -c "import json,sys; json.loads(sys.argv[1])" "$line" 2>/dev/null; then
    echo "FAIL: line $line_no is not valid JSON: ${line:0:80}" >&2
    bad_lines=$((bad_lines + 1))
  fi
done < "$RESULTS_FILE"

if [[ $bad_lines -gt 0 ]]; then
  echo "FAIL: $bad_lines invalid JSON lines in $RESULTS_FILE" >&2
  exit 1
fi
echo "JSON: $line_no lines, all valid"

for leaf_bytes in "${LEAF_LIST[@]}"; do
  bname="S4096L${leaf_bytes}"
  bdir="$OUT/build/$bname"
  n_oleans=$(find "$bdir" -name "*.olean" 2>/dev/null | wc -l)
  echo "config=$bname  oleans=$n_oleans"
  if [[ "$n_oleans" -eq 0 ]]; then
    echo "FAIL: no oleans in $bdir" >&2
    exit 1
  fi
done

echo "Smoke check passed."
echo "Results: $RESULTS_FILE"
