#!/usr/bin/env python3
"""Inventory executable ELF function symbols for the SQLite pure IR fixture."""
import argparse
from bisect import bisect_left
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
from graphlib import CycleError, TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

JCC = set("ja jae jb jbe je jg jge jl jle jne jno jnp jns jo jp js".split())
CONDITIONS = {mnemonic[1:] for mnemonic in JCC}
SCALAR = set("""
    adc add and bsf bsr bswap bt btc btr bts cbw cdq cdqe clc cmc cmp cqo cwd
    dec div idiv imul inc mov movabs movsx movsxd movzx mul neg not or popcnt
    rcl rcr rol ror sal sar sbb shl shld shr shrd stc sub test xchg xor
""".split())
SCALAR |= {prefix + cond for prefix in ("cmov", "set") for cond in CONDITIONS}
GPR = r"(?:[re]?(?:ax|bx|cx|dx|si|di|bp|sp)|[abcd][lh]|[sd]il|[bs]pl|r(?:[89]|1[0-5])[bwd]?)"
IMM = r"(?:-?(?:0x[\da-f]+|\d+))"
OPERAND = re.compile(fr"{GPR}|{IMM}")
EA = re.compile(fr"(?:{GPR}|{IMM})(?:[+*-](?:{GPR}|{IMM}))*")
PADDING = re.compile(r"(?:(?:cs|ds|ss|es|fs|gs|data16|addr32|rex(?:\.[WXRB]+)?) )*nop(?: |$)")
SYMBOL = re.compile(r"^\s*(\d+):\s+([\da-f]+)\s+(\d+)\s+FUNC\s+(\S+)\s+(\S+)\s+(\d+)\s+(\S+)$")
SECTION = re.compile(r"^\s*\[\s*(\d+)\]\s+(\S+)\s+PROGBITS\s+([\da-f]+)\s+([\da-f]+)\s+([\da-f]+)\s+\S+\s+(\S+)")
DECODE = re.compile(r"^\s*([\da-f]+):\t((?:[\da-f]{2} )+)\s*\t(.*)$")
CLONE = re.compile(r"\.(?:isra|constprop|part|cold|llvm|clone)(?:\.|$)")
RELOC8 = {"R_X86_64_64", "R_X86_64_GLOB_DAT", "R_X86_64_JUMP_SLOT", "R_X86_64_RELATIVE"}
STACK_POINTER = re.compile(r"\b(?:rsp|esp|sp|spl)\b")


def run(*command):
    return subprocess.check_output(command, text=True, env={**os.environ, "LC_ALL": "C"})


@dataclass(frozen=True)
class Symbol:
    index: int
    name: str
    binding: str
    visibility: str
    section: int
    address: int
    size: int


@dataclass(frozen=True)
class Instruction:
    address: int
    raw: bytes
    text: str

    @property
    def next(self):
        return self.address + len(self.raw)


def elf_layout(path):
    header = run("readelf", "-Wh", path)
    for marker in ("ELF64", "little endian", "DYN (Shared object file)", "X86-64"):
        if marker not in header:
            raise ValueError(f"{path}: expected {marker}")
    sections = {}
    for line in run("readelf", "-WS", path).splitlines():
        match = SECTION.match(line)
        if match and "X" in match[6] and "A" in match[6]:
            sections[int(match[1])] = (match[2], *(int(x, 16) for x in match.group(3, 4, 5)))
    segments = []
    for line in run("readelf", "-Wl", path).splitlines():
        fields = line.split()
        if fields and fields[0] == "LOAD" and fields[6:-1] == ["R", "E"]:
            offset, address, _, size = (int(x, 16) for x in fields[1:5])
            segments.append((address, offset, size))
    dynamic = run("readelf", "-Wd", path)
    if re.search(r"\((?:REL|RELR|TEXTREL)\)", dynamic) or re.search(r"\(PLTREL\)\s+(?!RELA\b)\S+", dynamic):
        raise ValueError(f"{path}: unsupported REL, RELR or TEXTREL")
    # Check the relocation tables reported from the dynamic segment.
    writes = []
    for line in run("readelf", "-WrD", path).splitlines():
        fields = line.split()
        if len(fields) >= 3 and fields[2].startswith("R_X86_64_"):
            if fields[2] not in RELOC8:
                raise ValueError(f"{path}: unsupported dynamic relocation {fields[2]}")
            writes.append(int(fields[0], 16))
    sizes = [int(size) for size in re.findall(r"\((?:RELASZ|PLTRELSZ)\)\s+(\d+) \(bytes\)", dynamic)]
    if len(writes) * 24 != sum(sizes):
        raise ValueError(f"{path}: incomplete dynamic RELA inventory")
    return sections, segments, sorted(writes)


def symbols(path, sections):
    tables = run("readelf", "-Ws", path).split("\nSymbol table '.symtab'")
    if len(tables) != 2:
        raise ValueError(f"{path}: expected one static symbol table")
    for line in tables[1].splitlines():
        match = SYMBOL.match(line)
        if match and int(match[6]) in sections:
            index, value, size, binding, visibility, section, name = match.groups()
            yield Symbol(int(index), name, binding, visibility, int(section), int(value, 16), int(size))


def disassemble(path):
    decoded = defaultdict(dict)
    section = None
    for line in run("objdump", "-dzw", "-M", "intel", path).splitlines():
        if line.startswith("Disassembly of section "):
            section = line.removeprefix("Disassembly of section ").removesuffix(":")
        match = DECODE.match(line)
        if match:
            address = int(match[1], 16)
            text = " ".join(match[3].split("#", 1)[0].split())
            decoded[section][address] = Instruction(address, bytes.fromhex(match[2]), text)
    return decoded


def instruction_effect(insn):
    """Return a mnemonic, syntactic shape or blocker, and a direct branch target."""
    mnemonic, _, operand_text = insn.text.partition(" ")
    operands = [operand.strip() for operand in operand_text.split(",")]
    if insn.raw == b"\xc3" and insn.text == "ret":
        return mnemonic, "return", None
    if PADDING.match(insn.text):
        return "nop", "scalar", None
    if mnemonic in JCC | {"jmp"}:
        target = re.fullmatch(r"([\da-f]+)(?: <[^>]+>)?", operand_text)
        if target:
            return mnemonic, "branch", int(target[1], 16)
        return mnemonic, "indirect transfer", None
    if mnemonic.startswith("call"):
        return mnemonic, "call", None
    if mnemonic in {"push", "pop", "leave", "enter", "ret", "retf"}:
        return mnemonic, "implicit stack effect", None
    if STACK_POINTER.search(operand_text):
        return mnemonic, "explicit stack pointer", None
    if mnemonic == "lea" and len(operands) == 2:
        dest, address = operands
        if re.fullmatch(GPR, dest) and address.startswith("[") and address.endswith("]"):
            if EA.fullmatch(address[1:-1]):
                return mnemonic, "scalar", None
    if "rip" in operand_text:
        return mnemonic, "RIP-relative dependency", None
    if any("[" in operand or ":" in operand for operand in operands):
        return mnemonic, "memory operand", None
    if mnemonic in SCALAR and (not operand_text or all(OPERAND.fullmatch(op) for op in operands)):
        return mnemonic, "scalar", None
    return mnemonic, "instruction outside whitelist", None


def classify(body, start):
    work = [start]
    edges = {}
    shapes = {}
    reasons = set()
    while work:
        pc = work.pop()
        if pc in edges:
            continue
        if pc not in body:
            reasons.add("interior or out-of-region CFG edge")
            continue
        insn = body[pc]
        mnemonic, shape, target = instruction_effect(insn)
        shapes[pc] = (mnemonic, shape, target)
        successors = []
        if shape == "branch":
            successors.append(target)
            if mnemonic != "jmp":
                successors.append(insn.next)
        elif shape == "scalar":
            successors.append(insn.next)
        elif shape != "return":
            reasons.add(shape)
        edges[pc] = successors
        work.extend(successors)
    if not any(shape == "return" for _, shape, _ in shapes.values()):
        reasons.add("no RET reached through allowed instructions")
    if reasons:
        return "C", sorted(reasons), shapes
    try:
        TopologicalSorter(edges).prepare()
    except CycleError:
        return "cycle", ["requires loop-bound review"], shapes
    branch = any(shape == "branch" for _, shape, _ in shapes.values())
    return ("B" if branch else "A"), [], shapes


def scan(path, include=()):
    sections, segments, writes = elf_layout(path)
    data = path.read_bytes()
    decoded = disassemble(path)
    rows = []
    for symbol in symbols(path, sections):
        row = asdict(symbol)
        rows.append(row)
        start, end = symbol.address, symbol.address + symbol.size
        name, address, offset, size = sections[symbol.section]
        row["section"] = name
        row["kind"] = ("local-clone" if CLONE.search(symbol.name) else
                       "local-exact" if symbol.binding == "LOCAL" else "nonlocal-exact")
        row.update(category="C", blockers=[])
        if start == end:
            row["blockers"] = ["zero-sized symbol"]
            continue
        file_offset = offset + start - address
        maps = [off + start - va for va, off, extent in segments if va <= start < end <= va + extent]
        if not (address <= start < end <= address + size and maps == [file_offset]
                and 0 <= file_offset < file_offset + symbol.size <= len(data)):
            row["blockers"] = ["no unique file-backed RX extent"]
            continue
        raw = data[file_offset:file_offset + symbol.size]
        row.update(file_offset=file_offset, body_sha256=sha256(raw).hexdigest())
        write = bisect_left(writes, start - 7)
        if write < len(writes) and writes[write] < end:
            row["blockers"] = ["dynamic relocation intersects extent"]
            continue
        pc = start
        body = {}
        while pc < end:
            insn = decoded[name].get(pc)
            if not insn or insn.next > end or insn.raw != raw[pc - start:insn.next - start]:
                break
            body[pc] = insn
            pc = insn.next
        if pc != end:
            row["blockers"] = ["incomplete contiguous decode"]
            continue
        category, blockers, shapes = classify(body, start)
        row.update(category=category, blockers=blockers, instructions=len(body))
        if category != "C" or symbol.name in include:
            ops = []
            for pc, (mnemonic, shape, target) in sorted(shapes.items()):
                if shape == "branch":
                    ops.append(f"{mnemonic} +0x{target - start:x}")
                elif mnemonic != "nop":
                    ops.append(body[pc].text)
            row.update(body_hex=raw.hex(), normalized=ops if category != "C" else None,
                       decode=[{"offset": pc - start, "bytes": insn.raw.hex(),
                                "asm": insn.text, "visited": pc in shapes}
                               for pc, insn in body.items()])
    extents = {(row["address"], row["size"]) for row in rows if row["size"]}
    return {"abi": "SysV AMD64", "elf_sha256": sha256(data).hexdigest(), "symbol_rows": len(rows),
            "nonzero_extents": len(extents), "dynamic_relocations": len(writes),
            "categories": dict(Counter(row["category"] for row in rows)),
            "symbols": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(json.dumps(scan(args.elf), indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
