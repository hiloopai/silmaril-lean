#!/usr/bin/env bash
# From the Silmaril root with the pinned dependencies installed.
set -euo pipefail
t=tests/ssa/cumulative
targets=$(python3 -B "$t/split_edition.py" --targets)
make check CHECK_TARGETS="$targets"
node tests/ssa/krishnaswami/check_docs.cjs
python3 -B tests/ssa/krishnaswami/check_current.py --indices
python3 -u -B "$t/split_edition.py"
for edition in 4e6bef02 F590ad4c Current; do
  lake env leanchecker --fresh "Silmaril.SSA.Krishnaswami${edition}.Thms"
done
if (( $# )); then
  python3 -u -B "$t/split_edition.py" "$@"
fi
