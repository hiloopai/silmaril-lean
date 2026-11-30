#!/usr/bin/env python3
"""Rebuild and replay the SQLite 3.54.1 validJulianDay ET_REL fixture."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check import ROOT, check_module, pinned_file, propose_registers, render_register_ops, replay

SOURCE = ROOT / "corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c"
SOURCE_SHA256 = "0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52"
OBJECT_SHA256 = "fbd4a51a969ab7b20867a8550782b6b23edfcfd3ab4417db426ef0ec03143fa5"
GCC = "gcc (Debian 14.2.0-19) 14.2.0"
FLAGS = (
    "-std=gnu11", "-O2", "-g0", "-march=x86-64", "-fPIC",
    "-ffp-contract=off", "-fno-fast-math", "-fno-inline", "-ffunction-sections",
    "-DHAVE_LOCALTIME_R=1", "-DSQLITE_THREADSAFE=1", "-DSQLITE_OMIT_LOAD_EXTENSION=1",
)
SYMBOL = "validJulianDay"
SECTION = f".text.{SYMBOL}"


def run(*command, cwd=None):
    env = dict(os.environ, LC_ALL="C", SOURCE_DATE_EPOCH="1762128000")
    return subprocess.run(command, cwd=cwd, env=env, check=True,
                          text=True, stdout=subprocess.PIPE).stdout


def extract(path, raw):
    header = run("readelf", "-hW", path)
    for pattern in (r"Class:\s+ELF64", r"Data:.*little endian", r"Type:\s+REL\b",
                    r"Machine:\s+Advanced Micro Devices X86-64"):
        if not re.search(pattern, header):
            raise ValueError(f"unexpected ELF header field for {pattern}")

    # Select by symbol-table identity first, then verify the symbol fills its
    # executable PROGBITS section. For ET_REL, st_value is section relative.
    symbols = [line.split() for line in run("readelf", "-sW", path).splitlines()
               if line.split()[-1:] == [SYMBOL]]
    [(entry, value, size, kind, binding, _, index, _)] = symbols
    if (int(value, 16), kind, binding) != (0, "FUNC", "LOCAL"):
        raise ValueError("expected a local STT_FUNC at section offset zero")
    index = int(index)
    size = int(size)
    sections = {}
    for line in run("readelf", "-SW", path).splitlines():
        match = re.match(r"\s*\[\s*(\d+)\]\s+(.*)", line)
        if match and int(match[1]) != 0:
            sections[int(match[1])] = match[2].split()
    name, kind, _, offset, section_size, _, flags, *_ = sections[index]
    offset = int(offset, 16)
    if (name, kind, flags, int(section_size, 16)) != (SECTION, "PROGBITS", "AX", size):
        raise ValueError("symbol does not fill the expected executable section")
    if not 0 < size <= len(raw) - offset:
        raise ValueError("symbol section extends beyond the file")
    for columns in sections.values():
        # sh_info is the destination section index, independent of table names.
        if columns[1] in ("REL", "RELR") or (columns[1] == "RELA" and int(columns[-2]) == index):
            raise ValueError("unsupported relocation table or relocation into the leaf")
    body = raw[offset:offset + size]
    function = {"base": 0, "entryOffset": 0, "abi": "sysv64",
                "relocationOffsets": [], "bytes": list(body)}
    incoming = []
    for line in run("readelf", "-rW", path).splitlines():
        if line.startswith("Relocation section "):
            table = line.split("'")[1]
        elif SECTION in line.split():
            incoming.append({"table": table, "entry": line.strip()})
    receipt = {
        "source_sha256": SOURCE_SHA256,
        "object_sha256": OBJECT_SHA256,
        "body_sha256": hashlib.sha256(body).hexdigest(),
        "compiler": GCC,
        "binutils": run("readelf", "--version").splitlines()[0],
        "flags": FLAGS,
        "source_date_epoch": 1762128000,
        "symbol": SYMBOL,
        "symbol_index": int(entry.rstrip(":")),
        "section": SECTION,
        "section_index": index,
        "section_offset": 0,
        "file_offset": offset,
        "size": size,
        "relocations_into_section": [],
        "references_to_section": incoming,
    }
    return function, receipt


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path, help="directory for the object and replay evidence")
    out = cli.parse_args().output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    pinned_file(SOURCE, SOURCE_SHA256)
    if run("gcc", "--version").splitlines()[0] != GCC or run("gcc", "-dumpmachine").strip() != "x86_64-linux-gnu":
        raise ValueError("expected the pinned Debian x86-64 GCC")
    path = out / "sqlite3.o"
    run("gcc", *FLAGS, "-c", SOURCE, "-o", path)
    raw = pinned_file(path, OBJECT_SHA256)
    with tempfile.TemporaryDirectory() as second:
        run("gcc", *FLAGS, "-c", SOURCE, "-o", "sqlite3.o", cwd=second)
        pinned_file(Path(second) / "sqlite3.o", OBJECT_SHA256)
    obj, receipt = extract(path, raw)
    write_json(out / "receipt.json", receipt)
    (out / "validJulianDay.objdump.txt").write_text(
        run("objdump", "-dw", "-j", SECTION, path.name, cwd=out), encoding="utf-8")
    (out / "validJulianDay.bin").write_bytes(bytes(obj["bytes"]))
    proposal = propose_registers(out / "validJulianDay.object.json", obj)
    proposal.check_returncode()
    candidate = json.loads(proposal.stdout)
    write_json(out / "validJulianDay.ir.json", candidate)
    check_module(out, "JulianDayFixture", f"""module

import Silmaril.Elf.Corpus.SqliteJulianDay.Thms

open Silmaril.Elf.Corpus.SqliteJulianDay
open Silmaril.X86.PureLeaf

def extracted : FunctionObject := ⟨⟨0, {obj["bytes"]}⟩, 0, .sysv64, []⟩
def proposed : List RegisterOp := {render_register_ops(candidate)}

example : extracted = object := rfl
example : proposed = candidate := by decide +kernel
example : checkRegisters extracted proposed = true := by decide +kernel

/-- info: 'Silmaril.Elf.Corpus.SqliteJulianDay.first_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_return
""")
    for module in ("Silmaril.Proofs.X86.PureLeaf.Sound",
                   "Silmaril.Proofs.Elf.Corpus.SqliteJulianDay",
                   "Silmaril.Elf.Corpus.SqliteJulianDay.Thms"):
        replay(module, out)
    print(f"Two matching ET_REL builds and checked {SYMBOL} IR in {out}")


if __name__ == "__main__":
    main()
