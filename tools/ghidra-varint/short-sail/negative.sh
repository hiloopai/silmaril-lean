#!/usr/bin/env bash
# Sourced in check.sh after the successful proof, with an isolated module path.
unset LEAN_PATH
mkdir "$tmp/wrong"
cd "$tmp/wrong"
python3 - <<'PY'
from pathlib import Path

source = Path("../cases/model.sail").read_text()
for before, after in [
    ("s.r_rax = 0x0000000000000001;\n  Next(256,",
     "s.r_rax = 0x0000000000000002;\n  Next(256,"),
    ("count = m.count + 1", "count = m.count + 2"),
]:
    if source.count(before) != 1:
        raise SystemExit("ambiguous Sail mutation")
    source = source.replace(before, after)
Path("model.sail").write_text(source)
PY
sail --warn-error --lean --lean-lib-path "$support" -o Lift model.sail
cd Lift
lake update --keep-toolchain
lake build --wfail +Lift.Model
export LEAN_PATH="$tmp/wrong/proof:$tools/backends/codec/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"
mkdir ../proof
cd ../proof
for unit in Dispatch Packing Slices; do
    cp "$here/$unit.lean.in" "$unit.lean"
    lean -DwarningAsError=true -o "$unit.olean" "$unit.lean"
done
cat > Witness.lean <<'LEAN'
import Packing
open ShortSail Silmaril.Machine.Ghidra.Varint
#guard Id.run do
  let .ok (n, m) := run 192 42 (encode CodecOracle.witness) 5 | return false
  return n == 2 && m.count == 2 && m.events.length == 1
LEAN
lean -DwarningAsError=true Witness.lean
for unit in Paths Memory; do
    cp "$here/$unit.lean.in" "$unit.lean"
    if lean -DwarningAsError=true "$unit.lean" > reject.log 2>&1; then
        echo "Wrong candidate passed $unit" >&2
        exit 1
    fi
    grep -Eq 'error: (Tactic .rfl. failed|unsolved goals|Type mismatch)' reject.log || {
        tail -c 600 reject.log >&2
        exit 1
    }
    echo "Well-typed wrong candidate rejected by $unit"
done
