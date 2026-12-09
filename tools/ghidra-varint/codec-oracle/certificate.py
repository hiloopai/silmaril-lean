"""Reify raw oracle columns, independently of the byte-expression compressor."""
import json
from pathlib import Path
import sys

out = Path(sys.argv[1])
ns = "Silmaril.Machine.Ghidra.Varint.CodecOracle"
lines = [f"module\nimport {ns}.Snapshot\nnamespace {ns}.Certificate\n",
         "set_option maxRecDepth 16384\nset_option maxHeartbeats 8000000\n"]
image = list(bytes.fromhex((Path(__file__).parents[1] / "codec/codec.hex").read_text()))
lines.append(f"theorem image_exact : image = {image} := rfl")
blocks = {}


def block(xs):
    if len(set(xs)) == 1:
        return f"(List.replicate 128 {xs[0]})"
    key = tuple(xs)
    if key not in blocks:
        name = f"chunk{len(blocks)}"
        blocks[key] = name
        lines.append(f"def {name} : List Nat := {xs}")
    return blocks[key]


def column(data, count):
    if len(data) != 128 * count:
        raise ValueError("wrong column length")
    cols = [block(data[i:i+128]) for i in range(0, len(data), 128)]
    if len(set(cols)) == 1:
        return f"(List.replicate {count} {cols[0]})"
    return "[" + ", ".join(cols) + "]"


for name, first, count in [("put1", 0, 1), ("put2", 128, 127), ("get1", 0, 1), ("get2", 0, 128)]:
    rows, ret, data = json.loads((out / f"{name}.json").read_text())
    stream = iter(data)
    body = []
    for pc, fetch, nxt, sp, halt, ops in rows:
        access = []
        for kind, addr in ops:
            k = {":R": ".read", ":W": ".write"}[kind]
            access.append(f"⟨{k}, {addr}, {column(next(stream), count)}⟩")
        body.append(f"({pc}, {fetch}, {nxt}, {sp}, {str(halt).lower()}, [{', '.join(access)}])")
    if next(stream, None) is not None:
        raise ValueError("trailing columns")
    lines.append(f"theorem {name}_exact : tabulate {name} {first} {count} = "
                 f"({ret}, [{', '.join(body)}]) := rfl")
    lines.append(f"#print axioms {name}_exact")
lines.append(f"end {ns}.Certificate")
(out / "Certificate.lean").write_text("\n".join(lines) + "\n")
