#!/usr/bin/env bash
# Deterministic replay, fresh kernel verification, transitive axiom audit,
# PyVEX / C LibVEX structural check, and Sail oracle overlay replay for the
# bidirectional VEX <-> Ghidra SQLite varint bridge.
#
# Usage:
#   tools/ghidra-varint/vex-ghidra/check.sh [--skip-pyvex] [--skip-fresh]
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../../.." && pwd)"
cd "${REPO_ROOT}"

SKIP_PYVEX=0
SKIP_FRESH=0
for arg in "$@"; do
  case "$arg" in
    --skip-pyvex) SKIP_PYVEX=1 ;;
    --skip-fresh) SKIP_FRESH=1 ;;
    *)
      echo "Unknown argument: $arg" >&2
      exit 2
      ;;
  esac
done

PYTHON_BIN="${VEX_PYTHON:-}"
if [[ -z "${PYTHON_BIN}" ]]; then
  PYTHON_BIN="$(command -v python3)"
fi
if [[ ! -x "${PYTHON_BIN}" ]]; then
  echo "ERROR: Python interpreter not executable: ${PYTHON_BIN}" >&2
  exit 1
fi

echo "==> [1/7] SHA-256 provenance manifest check"
sha256sum -c tools/ghidra-varint/vex-ghidra/PROVENANCE.sha256

echo "==> [2/7] Static hygiene check (zero sorry / admit / native_decide / custom axiom in VexGhidra)"
"${PYTHON_BIN}" - <<'PY'
import glob, re, sys

paths = sorted(
    glob.glob("Silmaril/Machine/Ghidra/Varint/VexGhidra/*.lean")
    + glob.glob("Silmaril/Proofs/Machine/Ghidra/Varint/VexGhidra/*.lean")
    + glob.glob("tools/ghidra-varint/vex-ghidra/length-oracle/*.lean")
    + glob.glob("tools/ghidra-varint/vex-ghidra/codec-oracle/*.lean")
)

def strip_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i:i+2] == "/-":
                depth += 1; i += 2
            elif src[i:i+2] == "-/":
                depth -= 1; i += 2
            elif src[i] == "\n":
                out.append("\n"); i += 1
            else:
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_str = False; i += 1
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i:i+2] == "/-":
                depth = 1; i += 2
            elif src[i:i+2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                in_str = True; i += 1
            else:
                out.append(src[i]); i += 1
    return "".join(out)

bad = []
pat = re.compile(r"\b(sorry|admit|native_decide)\b|^\s*axiom\b", re.MULTILINE)
for p in paths:
    cleaned = strip_comments(open(p).read())
    for m in pat.finditer(cleaned):
        line = cleaned[:m.start()].count("\n") + 1
        bad.append(f"{p}:{line}: {m.group(0)}")

if bad:
    print("ERROR: disallowed keyword found in Lean code:\n" + "\n".join(bad), file=sys.stderr)
    sys.exit(1)
print(f"OK: scanned {len(paths)} Lean files — zero sorry / admit / native_decide / custom axiom")
PY

echo "==> [3/7] Build core VEX <-> Ghidra bridge (--wfail)"
lake -d tools/ghidra-varint build --wfail \
  +Silmaril.Machine.Ghidra.Varint.VexGhidra.Thms \
  +Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Checks

echo "==> [4/7] Transitive Lean.collectAxioms audit on public Thms & Checks"
lake -d tools/ghidra-varint env lean --stdin <<'EOF'
import Lean
import Silmaril.Machine.Ghidra.Varint.VexGhidra.Thms
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Checks

open Lean in
#eval show MetaM Unit from do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let names : List Name := [
    `Silmaril.Machine.Ghidra.Varint.VexGhidra.length_checked_all_six_agree,
    `Silmaril.Machine.Ghidra.Varint.VexGhidra.length_vexToGhidra_checked_preserves_ok,
    `Silmaril.Machine.Ghidra.Varint.VexGhidra.length_ghidraToVex_checked_iff,
    `Silmaril.Machine.Ghidra.Varint.VexGhidra.length_packetsToVex_checked_preserves_ok,
    `Silmaril.Machine.Ghidra.Varint.VexGhidra.length_packetsToVex_checked_reflects_ok,
    `Silmaril.Machine.Ghidra.Varint.VexGhidra.codec_checked_short_all_six_agree,
    `Silmaril.Machine.Ghidra.Varint.VexGhidra.codec_full_ghidraToVex_checked_iff,
    `Silmaril.Machine.Ghidra.Varint.VexGhidra.codec_full_roundTrip_GVG_preserves_ok,
    `Silmaril.Machine.Ghidra.Varint.VexGhidra.codec_vexToGhidra_checked_preserves_ok,
    `Silmaril.Machine.Ghidra.Varint.VexGhidra.codec_ghidraToVex_checked_iff,
    `Silmaril.Machine.Ghidra.Varint.VexGhidra.codec_packetsToVex_checked_preserves_ok,
    `Silmaril.Machine.Ghidra.Varint.VexGhidra.codec_packetsToVex_checked_reflects_ok,
    `Silmaril.Machine.Ghidra.Varint.VexGhidra.mixReady_inhabited,
    `Silmaril.Machine.Ghidra.Varint.VexGhidra.bridge_monotonicity_refinement_and_mix,
    `Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Checks.neg_length_self_target_split_ret_whole_program,
    `Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Checks.neg_codec_self_target_split_ret_whole_program,
    `Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Checks.neg_length_packet_self_target_split_ret,
    `Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Checks.neg_codec_packet_self_target_split_ret,
    `Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Checks.witness_conservative_dead_branch_fallthrough_rejected,
    `Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Checks.witness_execBlock_is_not_a_validator,
    `Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Checks.pos_vexLengthBlocks_well_formed,
    `Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Checks.pos_ghidraLengthFixtureAsVex_well_formed,
    `Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Checks.pos_lengthRoundTripVGV_well_formed,
    `Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Checks.pos_vexCodecShortBlocks_well_formed,
    `Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Checks.pos_ghidraCodecFixtureAsVex_well_formed,
    `Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Checks.pos_codecRoundTripVGV_well_formed
  ]
  for n in names do
    let axs ← collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses disallowed axiom {ax}"
    IO.println s!"OK {n}: {axs.toList}"
EOF

echo "==> [5/7] Build isolated Sail oracle overlays (--wfail + embedded axiom audits)"
lake -d tools/ghidra-varint/vex-ghidra/length-oracle build --wfail
lake -d tools/ghidra-varint/vex-ghidra/codec-oracle build --wfail

if [[ "${SKIP_FRESH}" -eq 0 ]]; then
  echo "==> [6/7] Independent fresh kernel replay (leanchecker --fresh)"
  lake -d tools/ghidra-varint env leanchecker --fresh Silmaril.Machine.Ghidra.Varint.VexGhidra.Thms
  lake -d tools/ghidra-varint env leanchecker --fresh Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Checks
  lake -d tools/ghidra-varint/vex-ghidra/length-oracle env leanchecker --fresh Checks
  lake -d tools/ghidra-varint/vex-ghidra/codec-oracle env leanchecker --fresh Checks
else
  echo "==> [6/7] Skipped leanchecker --fresh (--skip-fresh)"
fi

if [[ "${SKIP_PYVEX}" -eq 0 ]]; then
  echo "==> [7/7] External PyVEX / C LibVEX structural check (NOT a semantic certificate)"
  "${PYTHON_BIN}" tools/ghidra-varint/vex-ghidra/export_vex.py --check
  "${PYTHON_BIN}" tools/ghidra-varint/vex-ghidra/validate_pyvex.py
else
  echo "==> [7/7] Skipped PyVEX / LibVEX check (--skip-pyvex)"
fi

echo "ALL VEX <-> GHIDRA CHECKS PASSED."
