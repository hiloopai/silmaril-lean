#!/usr/bin/env python3
"""Replay and check the pinned exporter with independent GNU and LLVM decoders."""

import argparse
import collections
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

# Half-open original ELF VAs. Each slice starts and ends at an instruction boundary.
SLICES = {
    "btreeParseCellPtrNoPayload": (0x117B0, 0x117E2),
    "sqlite3GetVarint prefix": (0x10A40, 0x10A78),
    "pthreadMutexEnter": (0x15590, 0x15595),
    "sqlite3_mutex_enter": (0xFF50, 0xFF61),
    "PLT resolver and getenv thunk": (0xF020, 0xF040),
    "sqlite3VdbeExec computed jump": (0xB46B0, 0xB46D4),
    "sqlite3VdbeExec indirect call": (0xB47A0, 0xB47C7),
}
ARTIFACT = "fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8"
FILES = {
    "inventory.json",
    "inventory-evidence.json",
    "one-byte-varint.json",
    "one-byte-varint-evidence.json",
}
INSTRUCTION = re.compile(r"^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2}\s+)+)(\S.*)$")
HEX_ADDRESS = re.compile(r"(?:0x)?([0-9a-f]+)(?:\s|$)")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def address(value):
    return None if value is None else int(value, 16)


def disassemble(tool, elf, start, end, *flags):
    command = [tool, "-d", *flags, f"--start-address={start:#x}",
               f"--stop-address={end:#x}", elf]
    output = subprocess.check_output(command, env={**os.environ, "LC_ALL": "C"}, text=True)
    instructions = {}
    cursor = start
    for line in output.splitlines():
        if match := INSTRUCTION.match(line):
            pc, raw, assembly = match.groups()
            pc = int(pc, 16)
            raw = bytes.fromhex(raw)
            require(pc == cursor, f"{tool}: noncontiguous decode at {pc:#x}")
            instructions[pc] = (raw, assembly)
            cursor += len(raw)
    require(cursor == end, f"{tool}: slice truncated at {cursor:#x} (expected {end:#x})")
    return instructions


def transfers(instructions):
    rows = {}
    for pc, (raw, assembly) in instructions.items():
        mnemonic, *operands = assembly.split(maxsplit=1)
        operand = operands[0] if operands else ""
        indirect = operand.startswith("*")
        if mnemonic in {"call", "callq"}:
            kind = "indirect-call" if indirect else "direct-call"
        elif mnemonic in {"jmp", "jmpq"}:
            kind = "indirect-jump" if indirect else "direct-jump"
        elif mnemonic.startswith("j"):
            kind = "conditional-jump"
        else:
            continue
        target = slot = None
        if not indirect:
            match = HEX_ADDRESS.match(operand)
            require(match is not None, f"unrecognized direct operand at {pc:#x}: {assembly}")
            target = int(match[1], 16)
        elif "(%rip)" in operand:
            match = HEX_ADDRESS.match(operand.partition("#")[2].lstrip())
            require(match is not None, f"unrecognized RIP operand at {pc:#x}: {assembly}")
            slot = int(match[1], 16)
        rows[pc] = (raw, kind, target, slot)
    return rows


def check_graph(path):
    tag, (provenance, nodes, rows) = json.loads(path.read_bytes())
    require(tag == "silmaril/call-graph/v1", f"{path.name}: bad tag")
    require(len(provenance) == 3 and provenance[0] == ARTIFACT
            and all(isinstance(s, str) for s in provenance), f"{path.name}: bad provenance")
    node_ids = [node for node, label in nodes if isinstance(label, str)]
    require(node_ids == sorted(set(node_ids)) and len(node_ids) == len(nodes),
            f"{path.name}: bad node IDs or labels")
    node_ids = set(node_ids)
    keys = [(caller, site) for caller, site, *_ in rows]
    require(keys == sorted(set(keys)), f"{path.name}: duplicate or unsorted sites")
    for caller, site, kind, mode, targets in rows:
        require(caller in node_ids and re.fullmatch("[0-9a-f]{16}", site),
                f"{path.name}: bad caller or site at {site}")
        require(kind in {"call", "tail", "import", "unknown"} and mode in {"open", "finite"},
                f"{path.name}: bad kind or mode at {site}")
        require(targets == sorted(set(targets)) and set(targets) <= node_ids,
                f"{path.name}: bad targets at {site}")
    return nodes, rows


def verify(args, output):
    nodes, rows = check_graph(output / "inventory.json")
    sample_nodes, sample = check_graph(output / "one-byte-varint.json")
    require(len(sample_nodes) == 2 and sample == [[
        "va:00000000000117b0", "00000000000117ba", "call", "finite", ["va:0000000000010a40"],
    ]], "unexpected #5410 sample graph")
    evidence = json.loads((output / "inventory-evidence.json").read_bytes())
    by_pc = {address(row["site"]): row for row in evidence["transfers"]}
    require(len(by_pc) == len(evidence["transfers"]), "duplicate evidence site")
    require({(r[0], r[1]) for r in rows} == {
        (row["caller"], row["site"]) for row in by_pc.values() if row["disposition"] != "local-branch"
    } and all(row[3] == "open" for row in rows), "unexpected inventory site coverage or mode")
    graph_by_pc = {address(row[1]): row[2:] for row in rows}
    for pc, expected in {
        0x117BA: ["call", "open", ["va:0000000000010a40"]],
        0x15590: ["tail", "open", ["plt:000000000000fae0"]],
        0xFF55: ["unknown", "open", []],
        0xF026: ["unknown", "open", []],
        0xF030: ["import", "open", ["import:getenv@GLIBC_2.2.5"]],
        0xB46D2: ["unknown", "open", []],
        0xB47BD: ["call", "open", []],
    }.items():
        require(graph_by_pc.get(pc) == expected, f"unexpected graph row at {pc:#x}")

    compared = {}
    for name, (start, end) in SLICES.items():
        gnu = disassemble(args.gnu, args.elf, start, end, "-w", "-z")
        llvm = disassemble(args.llvm, args.elf, start, end, "--disassemble-zeroes")
        require({pc: raw for pc, (raw, _) in gnu.items()} ==
                {pc: raw for pc, (raw, _) in llvm.items()}, f"{name}: decoder byte boundaries differ")
        observed = {
            pc: (bytes.fromhex(row["bytes"]), row["class"],
                 address(row["direct_target"]), address(row["rip_memory_address"]))
            for pc, row in by_pc.items() if start <= pc < end
        }
        require(transfers(gnu) == transfers(llvm) == observed,
                f"{name}: transfer mismatch between GNU, LLVM and exporter")
        compared[name] = {"instructions": len(gnu), "transfers": len(observed)}

    relocations = evidence["dynamic_relocations"]
    for source, target in {0x10C770: 0xFDD0, 0x10C778: 0xFD90}.items():
        matches = [row for row in relocations if address(row["address"]) == source]
        require(len(matches) == 1 and address(matches[0]["code_pointer_target"]) == target
                and matches[0]["function_pointer_candidate"] is None,
                f"missing relocation to uncovered entry at {source:#x}")
        require(any(address(start) <= target < address(end)
                    for start, end in evidence["uncovered_executable_ranges"]),
                f"code coverage gap missing at {target:#x}")
    return {
        "artifact_sha256": ARTIFACT,
        "gnu_objdump": subprocess.check_output([args.gnu, "--version"], text=True).splitlines()[0],
        "llvm_objdump": subprocess.check_output([args.llvm, "--version"], text=True).splitlines()[0],
        "comparisons": compared,
        "inventory": {
            "nodes": len(nodes),
            "sites": len(rows),
            "sites_without_target_hints": sum(not row[4] for row in rows),
            "transfers": dict(collections.Counter(row["class"] for row in by_pc.values())),
            "decoded_instructions": sum(region["instructions"] for region in evidence["regions"]),
            "uncovered_ranges": len(evidence["uncovered_executable_ranges"]),
            "uncovered_bytes": sum(address(end) - address(start)
                                   for start, end in evidence["uncovered_executable_ranges"]),
            "dynamic_relocations": len(relocations),
            "relocations_to_code": sum(row["code_pointer_target"] is not None for row in relocations),
            "relocations_to_scanned_entries": sum(row["function_pointer_candidate"] is not None
                                                  for row in relocations),
        },
        "export_sha256": {
            name: hashlib.sha256((output / name).read_bytes()).hexdigest() for name in sorted(FILES)
        },
    }


def run(args):
    with tempfile.TemporaryDirectory() as temporary:
        root = Path(temporary)
        outputs = [root / "first", root / "second"]
        for output in outputs:
            subprocess.run([args.exporter, args.elf, output], check=True)
            require({path.name for path in output.iterdir()} == FILES, "unexpected exporter files")
        for name in FILES:
            require((outputs[0] / name).read_bytes() == (outputs[1] / name).read_bytes(),
                    f"{name}: replay mismatch")
        report = verify(args, outputs[0])

        mutated = bytearray(args.elf.read_bytes())
        mutated[0x117BB] ^= 1  # File offset equals VA in the pinned caller window.
        bad_elf = root / "changed.so"
        bad_elf.write_bytes(mutated)
        result = subprocess.run([args.exporter, bad_elf, root / "rejected"],
                                capture_output=True, text=True)
        require(result.returncode != 0 and "ELF SHA-256 mismatch" in result.stderr
                and not (root / "rejected").exists(), "mutated input was not rejected at the pin")
        report["byte_identical_replay"] = True
        report["mutated_elf_rejected"] = True
        print(json.dumps(report, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exporter", type=lambda value: Path(value).resolve())
    parser.add_argument("elf", type=Path)
    parser.add_argument("--gnu", default="objdump")
    parser.add_argument("--llvm", default="llvm-objdump-19")
    run(parser.parse_args())
