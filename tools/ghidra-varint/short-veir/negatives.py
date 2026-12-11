"""Require verifier acceptance, structural rejection and a kernel inequality."""

import json
from pathlib import Path
import subprocess

CASES = (
    ("branch", '"cf.cond_br"(%v196_6,', '"cf.cond_br"(%ventry_39,'),
    ("shadow", '"llvm.store"(%v248_32,', '"llvm.store"(%ventry_44,'),
    ("result", '"llvm.store"(%r567_rax, %ptr567_27)', '"llvm.store"(%r567_rax, %ptr567_29)'),
    ("event", '%r248_rdi, %v248_23, %v248_38)', '%v248_38, %v248_23, %r248_rdi)'),
    ("return", '"func.return"(%v548_2, %v548_1,', '"func.return"(%v548_1, %v548_2,'),
    ("scratch", '%byte59_40 = "llvm.load"(%ptr59_32)', '%byte59_40 = "llvm.load"(%ptr59_34)'),
)


def position(text, fragment):
    block = -1
    for line in text.splitlines()[1:]:
        if line.startswith("  ^"):
            block += 1
            op = 0
        elif '"' in line:
            if fragment in line:
                return block, op
            op += 1
    raise ValueError(fragment)


def main():
    ids = [json.loads(row) for row in Path("indices").read_text().splitlines()]
    text = Path("program.mlir").read_text()
    print("""module

public import ShortVeir.Emitted
import ShortVeir.Reify
import all Veir.IR.Basic

namespace ShortVeir
set_option maxRecDepth 16384

private def deps (o : Option OpView) := o.map (·.operands.toList)
""")
    for name, old, new in CASES:
        if text.count(old) != 1:
            raise SystemExit(f"expected a unique edit for {name}")
        i, j = position(text, old)
        path = f"bad-{name}.mlir"
        Path(path).write_text(text.replace(old, new))
        check = subprocess.run(["lean", "-DwarningAsError=true", "--run", "Inspect.lean", path],
                               capture_output=True, text=True)
        if check.returncode == 0 or "codec graph mismatch" not in check.stderr:
            raise SystemExit(f"{name} did not reach structural rejection: {check.stderr}")
        print(f"""private def bad_{name} : OpView := parse_row% "{path}" {ids[i][j+1]}

private theorem reject_{name} :
    (emitted.blocks[{i}]?).bind (·.ops[{j}]?) ≠ some bad_{name} := by
  have ne : deps ((emitted.blocks[{i}]?).bind (·.ops[{j}]?)) ≠ deps (some bad_{name}) :=
    by decide +kernel
  exact fun h => ne (congrArg deps h)
""")
    print("end ShortVeir")


if __name__ == "__main__":
    main()
