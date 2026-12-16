#!/usr/bin/env python3
"""Inventory the pinned ELF section sweep and classify exact slices with Lean."""
import argparse
import collections
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SO = ROOT / "corpus/elf/sqlite/x86_64/libsqlite3.so"
PIN = "fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8"


def read(*args, **kwargs):
    return subprocess.check_output(args, cwd=ROOT, text=True,
                                   env={**os.environ, "LC_ALL": "C"}, **kwargs)


def sections():
    # Require complete byte coverage of all CODE sections, including padding.
    lines = read("objdump", "-h", SO).splitlines()
    result = {}
    for header, flags in zip(lines, lines[1:]):
        if "CODE" in flags.split(", "):
            _, name, size, va, _, off, *_ = header.split()
            result[name] = (int(va, 16), int(off, 16), int(size, 16))
    if not result:
        raise ValueError("no executable sections")
    return result


def sweep(data, spans, plt):
    cursor = {name: base for name, (base, _, _) in spans.items()}
    section = None
    for line in read("objdump", "-dwz", "-M", "intel", SO).splitlines():
        if line.startswith("Disassembly of section "):
            section = line.split()[-1].removesuffix(":")
        if line.endswith("@plt>:"):
            addr, target = line.split()
            plt[int(addr, 16)] = target[1:-6]
        if "\t" not in line:
            continue
        addr, raw, asm = line.split("\t", 2)
        pc = int(addr.strip().removesuffix(":"), 16)
        code = bytes.fromhex(raw)
        base, off, _ = spans[section]
        file = pc - base + off
        if pc != cursor[section] or not code or data[file:file + len(code)] != code:
            raise ValueError(f"disassembly/ELF mismatch at {pc:x}")
        cursor[section] += len(code)
        yield section, pc, file, code, asm.strip()
    for name, (base, _, size) in spans.items():
        if cursor[name] != base + size:
            raise ValueError(f"incomplete disassembly in {name}")


def symbols():
    imports = {}
    funcs = []
    table = ""
    for line in read("readelf", "-Ws", SO).splitlines():
        if line.startswith("Symbol table"):
            table = line.split("'")[1]
        fields = line.split()
        if len(fields) < 8 or not fields[0].endswith(":"):
            continue
        _, value, size, kind, binding, _, index, name, *_ = fields
        if table == ".dynsym" and index == "UND":
            imports[name.split("@")[0]] = dict(symbol=name, kind=kind, binding=binding,
                                               direct_calls=0, direct_jumps=0)
        if table == ".symtab" and kind == "FUNC" and index.isdigit():
            funcs.append((int(value, 16), int(size, 0), name))
    return imports, funcs


def inventory(out):
    data = SO.read_bytes()
    if hashlib.sha256(data).hexdigest() != PIN:
        raise ValueError("unexpected SQLite binary")
    spans = sections()
    plt = {}
    rows = list(sweep(data, spans, plt))
    # The pinned ELF has one RX PT_LOAD. Include inter-section gaps when
    # constructing windows, stopping at the end of this segment.
    loads = [line.split() for line in read("readelf", "-lW", SO).splitlines()
             if line.strip().startswith("LOAD ") and " E " in line]
    [segment] = loads
    off, va, _, size = (int(value, 16) for value in segment[1:5])
    for base, pos, extent in spans.values():
        if not (base - va == pos - off and off <= pos and pos + extent <= off + size):
            raise ValueError("CODE section outside executable segment")
    stdin = "".join(f"{len(bs)} " + " ".join(map(str, data[pos:min(pos + 15, off + size)]))
                    + "\n" for _, _, pos, bs, _ in rows)
    imports, funcs = symbols()
    checked_symbols = collections.defaultdict(list)
    read("lake", "build", "--wfail", "+Silmaril.Machine.MachineIR.Dispatch.Defs",
         "+Silmaril.Machine.MachineIR.External.Defs", "+Silmaril.Machine.MachineIR.Leaves.Defs")
    tags = []
    for line in read("lake", "env", "lean", "-DwarningAsError=true", "--run",
                     HERE / "Inventory.lean", input=stdin).splitlines():
        if line.startswith("plt "):
            _, pc, name = line.split()
            if plt[int(pc)] != name:
                raise ValueError(f"PLT binding mismatch for {name}")
            imports[name]["modeled_plt"] = hex(int(pc))
        elif line.startswith("symbol "):
            _, name, pc, *raw = line.split()
            checked_symbols[name].append((int(pc), bytes(map(int, raw))))
        else:
            path, lane = line.split()
            tags.append((path, lane))
    paths = {}
    for row, tag in zip(rows, tags, strict=True):
        if paths.setdefault(row[3], tag) != tag:
            raise ValueError(f"inconsistent translation at {row[1]:x}")
    for name, slices in checked_symbols.items():
        start = slices[0][0]
        end = start + sum(len(bs) for _, bs in slices)
        if (start, end - start, name) not in funcs:
            raise ValueError(f"symbol extent mismatch for {name}")
        if slices != [(pc, bs) for _, pc, _, bs, _ in rows if start <= pc < end]:
            raise ValueError(f"instruction slice mismatch for {name}")
    counts = collections.Counter()
    lanes = collections.Counter()
    crosswalk = collections.defaultdict(collections.Counter)
    opcodes = collections.defaultdict(collections.Counter)
    per_section = collections.defaultdict(collections.Counter)
    branches = collections.Counter()
    starts = {}
    with (out / "instructions.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["section", "va", "offset", "bytes", "assembly", "path", "lane"])
        for section, pc, file, bs, asm in rows:
            path, lane = paths[bs]
            starts[pc] = (pc + len(bs), lane)
            writer.writerow([section, hex(pc), hex(file), bs.hex(), asm, path, lane])
            counts[path] += 1
            lanes[lane] += 1
            crosswalk[path][lane] += 1
            per_section[section][path] += 1
            words = asm.split()
            op = words[0]
            if op in ("cs", "data16") and "nop" in words:
                op = "nop"
            elif op in ("lock", "rep"):
                op += " " + words[1]
            opcodes[op][path] += 1
            if op in ("jmp", "call"):
                direct = re.fullmatch(r"[0-9a-f]+", words[1]) is not None
                branches[op + ("_direct" if direct else "_indirect")] += 1
                target = re.search(r"<([^<>]+)@plt>", asm)
                if direct and target and target[1] in imports:
                    key = "direct_calls" if op == "call" else "direct_jumps"
                    imports[target[1]][key] += 1

    def covered(pc, size, *, symbolic):
        end = pc + size
        while pc < end:
            if pc not in starts or starts[pc][1] == "undecoded":
                return False
            if symbolic and starts[pc][1] == "concrete":
                return False
            pc = starts[pc][0]
        return pc == end

    extents = {(pc, size) for pc, size, _ in funcs if size}
    report = dict(sha256=PIN, sqlite="3.54.1", architecture="ELF64 x86-64 LE",
                  objdump=read("objdump", "--version").splitlines()[0],
                  bytes=sum(size for _, _, size in spans.values()), sites=len(rows),
                  checked_symbols=sorted(checked_symbols),
                  checked_sites=sum(map(len, checked_symbols.values())),
                  legacy_sites=sum(counts[k] for k in ("bir", "integer", "simd")),
                  paths=counts, lanes=lanes, lanes_by_path=crosswalk, unique_slices=len(paths),
                  unique_paths=collections.Counter(path for path, _ in paths.values()),
                  unique_lanes=collections.Counter(lane for _, lane in paths.values()),
                  sections=per_section, mnemonics=opcodes, branches=branches, imports=imports,
                  function_rows=len(funcs), nonempty_extents=len(extents),
                  fully_classified_extents=sum(covered(*ext, symbolic=False) for ext in extents),
                  fully_symbolic_extents=sum(covered(*ext, symbolic=True) for ext in extents))
    (out / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(f"{len(rows)} sites, {len(extents)} distinct nonempty function extents")
    print('Decode paths', dict(counts))
    print('Summary lanes', dict(lanes))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="a new output directory")
    args = parser.parse_args()
    args.out.mkdir(parents=True)
    inventory(args.out)
