#!/usr/bin/env bash
# Verify the theory-erasure fixtures tests/erasure/cadical-2.1.3 against their receipt
# (docs/projects/logic/tla-alethe.md, "Theory erasure to LRAT"): every file's SHA-256. With
# CADICAL=<path to a cadical 2.1.3 executable built from the receipt's source archive>, also
# check its version and regenerate every LRAT proof with the receipt's exact arguments, failing
# if any differs. This script never downloads or builds the solver. Lean checks the DIMACS file
# against the emitted CNF and the LRAT proof against that CNF; the solver is not trusted.
#   scripts/erasure/check-fixtures.sh
#   CADICAL=/path/to/cadical-rel-2.1.3/build/cadical scripts/erasure/check-fixtures.sh
set -euo pipefail
cd "$(dirname "$0")/../../tests/erasure/cadical-2.1.3"
python3 -I - "${CADICAL:-}" <<'PY'
import hashlib, json, os, subprocess, sys, tempfile
receipt = json.load(open("receipt.json"))
sha = lambda path: hashlib.sha256(open(path, "rb").read()).hexdigest()
bad = [f for f, h in receipt["files"].items() if sha(f) != h]
if bad:
    sys.exit(f"error: hash mismatch: {bad}")
print(f"erasure fixtures: {len(receipt['files'])} files match receipt.json")
cadical = sys.argv[1]
if not cadical:
    sys.exit(0)
version = subprocess.run([cadical, "--version"], capture_output=True, text=True, check=True).stdout.strip()
if version != receipt["version"]:
    sys.exit(f"error: CADICAL reports version {version}, expected {receipt['version']}")
with tempfile.TemporaryDirectory() as scratch:
    for run in receipt["runs"]:
        proof = os.path.join(scratch, run["output"])
        result = subprocess.run([cadical, *run["args"], proof], capture_output=True)
        if result.returncode != 20:
            sys.exit(f"error: {run['problem']} was not refuted (exit {result.returncode})")
        if open(proof, "rb").read() != open(run["output"], "rb").read():
            sys.exit(f"error: {run['output']} differs from a fresh run")
print(f"erasure fixtures: {len(receipt['runs'])} proofs regenerate identically")
PY
