"""Replay the hand-selected source and ELF checks reported in RESULTS.md."""

import argparse
from pathlib import Path
import re
import subprocess

from compare import read, write


# These windows exercise different join outcomes and include every measured ELF.
PROFILE_SITES = {
    ("3.54.1", "gcc"): [
        (0x117BA, "call", 74007, "sqlite3GetVarint"),
        (0x1128C, "jmp", 56739, "pcacheManageDirtyList"),
        (0x144D1, "call", 216103, "jsonbPayloadSizeWide"),
        (0x15590, "jmp", 31272, "pthread_mutex_lock"),
        (0x397CB, "jmp", 93887, "sqlite3_result_text16le"),
        (0xB46D2, "jmp", 97347, "switch( pOp->opcode )"),
        (0xB47BD, "call", 105810, "db->xProgress"),
    ],
    ("3.54.1", "clang"): [(0x18616, "call", 72511, "btreeLockCarefully")],
    ("3.50.4", "gcc"): [(0x113DA, "call", 72806, "getVarint")],
    ("3.46.1", "gcc"): [(0x1145A, "call", 71795, "getVarint")],
}


def check(holds, message):
    if not holds:
        raise ValueError(message)


def decode(tool, elf, address, size, operation):
    output = subprocess.check_output(
        [tool, "-d", f"--start-address={address}", f"--stop-address={address + size}", elf],
        text=True,
    )
    match = re.search(
        rf"^\s*{address:x}:\s*((?:[0-9a-f]{{2}}\s+)+)({operation}q?)\s+(.*)$",
        output, re.MULTILINE,
    )
    if not match:
        raise ValueError(f"{tool} did not decode a {operation} at {address:#x}")
    return "".join(match[1].split()), match[3].strip()


def addr2line(path, address):
    return subprocess.check_output(["addr2line", "-fi", "-e", path, hex(address)],
                                   text=True).splitlines()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("release")
    parser.add_argument("compiler")
    for arg in ("result", "source", "elf", "debug"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    data = read(args.result / "comparison.json")
    source = args.source.read_text().splitlines()
    sites = {int(row["site"], 16): row for row in data["binary_sites"]}
    samples = []
    compiler = args.compiler.removesuffix("-modular")
    for address, op, line, spelling in PROFILE_SITES[args.release, compiler]:
        row = sites[address]
        location = addr2line(args.debug, address)
        check(any(loc.endswith(f"sqlite3.c:{line}") for loc in location), f"debug line at {address:#x}")
        context = source[line - 1]
        if address == 0x397CB:  # DWARF line is the nearby BE wrapper's closing brace.
            context = "\n".join(source[line - 1:line + 7])
        check(spelling in context, f"source context at sqlite3.c:{line}")
        decodes = {}
        for tool in ("objdump", "llvm-objdump-19"):
            encoded, operand = decode(tool, args.elf, address, len(row["bytes"]) // 2, op)
            check(encoded == row["bytes"], f"{tool} instruction bytes at {address:#x}")
            if row["direct_target"]:
                check(int(operand.split()[0], 16) == int(row["direct_target"], 16),
                      f"{tool} direct destination at {address:#x}")
            else:
                check(operand.startswith("*"), f"{tool} indirect operand at {address:#x}")
            decodes[tool] = operand
        samples.append({
            "site": row, "source_line_context": context.strip(),
            "addr2line": location, "disassembly_operands": decodes,
        })

    auxiliary = {}
    if (args.release, args.compiler) == ("3.54.1", "gcc"):
        varint, tail, inline_call, plt, label, switch, callback = [sample["site"] for sample in samples]
        for row in (varint, tail, inline_call):
            check(len(row["source_sites"]["same_point"]) == 1, f"unique source point at {row['site']}")
        check(inline_call["source_caller_method"] == "dwarf-inline", "inline caller identity")
        check(plt["plt_relocation_hints"] == ["import:pthread_mutex_lock@GLIBC_2.2.5"], "PLT relocation")
        check(label["source_caller_method"] == "exact-symbol-name" and label["source_pair_present"],
              "label-only caller candidate")
        for row in (switch, callback):
            check(row["mode"] == "open" and not row["target_hints"], f"unresolved at {row['site']}")
        nodes = {row["id"]: row for row in data["binary_nodes"]}
        alias = nodes["va:0000000000023bc0"]
        symbols = subprocess.check_output(["readelf", "-Ws", args.elf], text=True)
        for name in ("sqlite3SelectDelete", "sqlite3SelectDeleteGeneric"):
            check(any(line.split()[-1:] == [name] and "0000000000023bc0" in line
                      for line in symbols.splitlines()), f"shared entry for {name}")
        check(len(alias["dwarf_candidates"]) == 1 and len(alias["exact_name_candidates"]) == 2,
              "DWARF body and ELF names at shared span")
        auxiliary["same_span_aliases"] = alias
        auxiliary["inline_byte_order"] = addr2line(args.debug, 0xB300A)
        check(auxiliary["inline_byte_order"][0] == "sqlite3Get4byte", "byte-order inline frame")
        check("get4byte" in source[83229], "byte-order macro at inline call point")
    elif compiler == "clang":
        field = "same_logical_line" if args.compiler.endswith("-modular") else "same_point"
        check(len(samples[0]["site"]["source_sites"][field]) == 1, f"controlled Clang {field}")
        auxiliary["inline_varint"] = addr2line(args.debug, 0x52628)
        check(auxiliary["inline_varint"][0] == "sqlite3GetVarint", "Clang inline varint frame")
    else:
        calls = {tuple(row["id"]): row for row in data["source_sites"]}
        hits = samples[0]["site"]["source_sites"]["same_point"]
        check(len(hits) == 1 and calls[tuple(hits[0])]["macro_expansions_at_point"] == ["getVarint"],
              "older varint macro expansion")
    write(args.result / "sample-checks.json", {"sites": samples, **auxiliary})


if __name__ == "__main__":
    main()
