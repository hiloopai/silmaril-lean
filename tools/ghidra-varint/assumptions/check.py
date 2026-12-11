#!/usr/bin/env python3
"""Static audit of the two pinned public images. No x86 instruction is executed."""

import argparse
import hashlib
import os
import re
import subprocess
import tempfile
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LEAN = ROOT.parents[1] / "Silmaril/Machine/Ghidra/Varint"
REV = "0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf"
URL = f"https://github.com/rems-project/sail-x86-from-acl2/blob/{REV}/model"
RET = [".LOAD_RAM .RIP .RSP", ".binary .INT_ADD .RSP .RSP (.k 8 8)", ".RETURN .RIP"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pinned(path, digest):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, f"changed {path.name}")
    return data.decode()


def image(directory, manifest, name, fixture):
    for line in pinned(directory / "SHA256SUMS", manifest).splitlines():
        digest, file = line.split()
        pinned(directory / file, digest)
    data = bytes.fromhex((directory / name).read_text())
    source = fixture.read_text()
    ops = {}
    for ident, body in re.findall(r"def (\w+) : List Op :=\s*(.*?)\n\n", source, re.S):
        if body.startswith("["):
            ops[ident] = [op.strip() for op in body[1:-1].split(",") if op.strip()]
        else:
            *head, tail = (op.strip() for op in body.split("::"))
            ops[ident] = head + ops[tail]
    packets = [(int(pc), int(size), ops[ident])
               for pc, size, ident in re.findall(r"⟨(\d+), (\d+), (ops\d+)⟩", source)]
    return data, packets


def disassemble(data):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "image"
        path.write_bytes(data)
        lines = subprocess.check_output(
            ["objdump", "-D", "-b", "binary", "-m", "i386:x86-64", "-w", "-Mintel", path],
            text=True, env={**os.environ, "LC_ALL": "C"},
        )
    return [(int(pc, 16), bytes.fromhex(raw), asm.split())
            for pc, raw, asm in re.findall(r"^\s*([0-9a-f]+):\t([^\t]+)\t(.+)$", lines, re.M)]


def form(raw, words):
    # Index the dispatch cases named in the ledger. objdump supplies lengths and operands.
    i = 0
    while raw[i] in (0x66, 0x2e) or 0x40 <= raw[i] <= 0x4f:
        i += 1
    opcode = raw[i:i + (2 if raw[i] == 0x0f else 1)]
    key = opcode.hex()
    if key in ("80", "81", "83", "c1", "0f1f"):
        key += f"/{(raw[i + len(opcode)] >> 3) & 7}"
    mnemonic = "nop" if "nop" in words or raw == b"\x66\x90" else words[0]
    return key, mnemonic


def edges(pc, size, words, ops):
    control = [line.split()[:2] for line in ops
               if line.startswith((".BRANCH ", ".CBRANCH ", ".RETURN "))]
    if words[0] == "ret":
        require(ops == RET, f"return linkage at {pc}")
        return []
    if words[0].startswith("j"):
        dst = int(words[1], 16)
        jump = words[0] == "jmp"
        expected = [".BRANCH" if jump else ".CBRANCH", str(dst)]
        require(control == [expected] and ops[-1].split()[:2] == expected, f"branch at {pc}")
        return [dst] if jump else [pc + size, dst]
    require(not control, f"unexpected control at {pc}")
    return [pc + size]


def audit(data, packets, entries, counts):
    insns = disassemble(data)
    require(len(insns) == len(packets), "marker count")
    graph, forms = {}, {}
    end = 0
    for (pc, raw, words), (start, size, ops) in zip(insns, packets):
        require(pc == start == end and size == len(raw) and raw == data[pc:pc + size],
                f"marker at {pc}")
        end += size
        graph[pc] = edges(pc, size, words, ops)
        forms[pc] = form(raw, words)
        if pc == 59:
            loads = [i for i, line in enumerate(ops) if line.startswith(".LOAD_RAM ")]
            stores = [i for i, line in enumerate(ops) if line.startswith(".STORE_RAM ")]
            require(raw.hex() == "806424f67f" and loads == [3, 6, 8, 10] and stores == [5],
                    "scratch accesses")
    require(end == len(data), "image extent")
    todo, seen = list(entries), set()
    while todo:
        pc = todo.pop()
        if pc not in seen:
            require(pc in graph, f"non-marker successor {pc}")
            seen.add(pc)
            todo.extend(graph[pc])
    totals = (end, len(graph), sum(len(ops) for _, _, ops in packets), len(seen))
    require(totals == counts, f"coverage counts {totals}")
    groups = defaultdict(list)
    for pc, key in forms.items():
        groups[key].append(str(pc) if pc in seen else f"({pc})")
    return groups


def dispatch(repo):
    def git(*args):
        return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()

    require(git("rev-parse", "HEAD") == REV, "wrong REMS revision")
    require(not git("diff", "--name-only", REV, "--", "model", "translator"), "changed REMS source")
    links = {}
    for prefix, file in [("", "step.sail"), ("0f", "two_byte_opcodes_dispatch.sail")]:
        # Use committed text. No emulator, extension splices, or generated files.
        source = git("show", f"{REV}:model/{file}")
        for line, entry in enumerate(source.splitlines(), 1):
            match = re.fullmatch(r"          (\d+) => \{", entry)
            if match:
                key = prefix + f"{int(match[1]):02x}"
                require(key not in links, f"ambiguous dispatch {key}")
                links[key] = f"{URL}/{file}#L{line}"
    return links


def reject(label, fn, *args):
    try:
        fn(*args)
    except ValueError as err:
        require(str(err) == label, f"unexpected rejection {err}")
        return
    raise ValueError(f"accepted mutation ({label})")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path, help="pinned REMS repository root")
    parser.add_argument("--table", action="store_true", help="print the table instead of comparing")
    args = parser.parse_args()
    links = dispatch(args.model)
    length = image(ROOT, "e332878e9742a65466de124611028cc8e87ef7abf4a03c66c429c1dcdc7479be",
                   "length.hex", LEAN / "Fixture.lean")
    codec = image(ROOT / "codec", "d62ff4a6975dfb6989cddce59d072312a63cee6f18ee12876711672cff5f7675",
                  "codec.hex", LEAN / "Codec/Fixture.lean")
    small = ([0], (33, 10, 98, 9))
    large = ([0, 192, 272], (784, 194, 1994, 181))
    a = audit(*length, *small)
    b = audit(*codec, *large)
    # Bypass file pins here to exercise structural checks.
    data, packets = length
    reject("branch at 9", audit, data[:10] + b"\x14" + data[11:], packets, *small)
    reject("return linkage at 32", audit, data, packets[:-1] + [(32, 1, RET[1:])], *small)
    dropped = [(p, s, ops[:6] + ops[7:] if p == 59 else ops) for p, s, ops in codec[1]]
    reject("scratch accesses", audit, codec[0], dropped, *large)
    rows = ["| Dispatch | Operation | Length PCs | Codec PCs |", "|---|---|---|---|"]
    for k in sorted(a.keys() | b.keys()):
        key, mnemonic = k
        href = links[key.split("/")[0]]
        left = ", ".join(a[k]) or "—"
        right = ", ".join(b[k]) or "—"
        rows.append(f"| [{key}]({href}) | {mnemonic} | {left} | {right} |")
    table = "\n".join(rows) + "\n"
    if args.table:
        print(table, end="")
    else:
        require((HERE / "coverage.md").read_text().endswith(table), "coverage table drift")
        print("9/10 length and 181/194 codec markers reachable. Three mutations rejected.")


if __name__ == "__main__":
    main()
