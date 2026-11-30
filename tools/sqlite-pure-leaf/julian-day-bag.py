#!/usr/bin/env python3
"""Check a pinned retention object against the Julian-day bag and replay the kernel proofs."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess

from check import check_module, pinned_file, replay

OBJECT_SHA256 = "fbd4a51a969ab7b20867a8550782b6b23edfcfd3ab4417db426ef0ec03143fa5"


def table(path, option):
    return subprocess.check_output(
        ["readelf", option, path], env=dict(os.environ, LC_ALL="C"), text=True
    ).splitlines()


def section_rows(path):
    rows = {}
    for line in table(path, "-SW"):
        match = re.match(r"\s*\[\s*(\d+)\]\s+(.*)", line)
        if match and int(match[1]):
            rows[int(match[1])] = match[2].split()
    return rows


def symbol_rows(path):
    rows = {}
    for line in table(path, "-sW"):
        cols = line.split(maxsplit=7)
        if len(cols) == 8 and re.fullmatch(r"\d+:", cols[0]):
            rows[int(cols[0][:-1])] = cols[1:]
    return rows


def extent(sections, symbols, name):
    [(symbol, row)] = [(index, row) for index, row in symbols.items() if row[-1] == name]
    value, size, kind, binding, _, index, _ = row
    index, size, value = int(index), int(size), int(value, 16)
    part = sections[index]
    if (kind, binding, value, part[0], part[1], part[6], int(part[4], 16)) != (
        "FUNC", "LOCAL", 0, ".text." + name, "PROGBITS", "AX", size
    ):
        raise ValueError(f"unexpected symbol/section extent for {name}")
    return {"name": name, "symbol": symbol, "section": index, "sectionOffset": value,
            "fileOffset": int(part[3], 16), "size": size, "alignment": int(part[-1])}


def relocations(path, sections):
    targets = {cols[0]: int(cols[-2]) for cols in sections.values() if cols[1] == "RELA"}
    rows = []
    for line in table(path, "-rW"):
        if line.startswith("Relocation section "):
            name = line.split("'")[1]
        else:
            cols = line.split()
            if len(cols) < 5 or not re.fullmatch(r"[0-9a-f]{16}", cols[0]):
                continue
            info = int(cols[1], 16)
            rows.append({"targetSection": targets[name], "offset": int(cols[0], 16),
                         "symbol": info >> 32, "kind": info & 0xffffffff,
                         "addend": int(cols[-1], 16) * (1 if cols[-2] == "+" else -1),
                         "name": cols[-3]})
    return rows


def lean_relocation(row):
    return "⟨{}, {}, {}, {}, {}⟩".format(
        row["targetSection"], row["offset"], row["symbol"], row["kind"], row["addend"]
    )


def lean_extent(name, ident, row):
    return f"""example :
    {ident}.slot = {row['symbol']} ∧
    {name}.code.space = .section {row['section']} ∧
    {name}.code.range.start = {row['sectionOffset']} ∧
    {name}.code.range.stop = {row['size']} ∧
    {name}.fileOffset = {row['fileOffset']} := by decide +kernel
"""


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path, help="output directory from julian-day.py")
    out = cli.parse_args().output.resolve()
    path = out / "sqlite3.o"
    raw = pinned_file(path, OBJECT_SHA256)
    sections, symbols = section_rows(path), symbol_rows(path)
    leaf = extent(sections, symbols, "validJulianDay")
    caller = extent(sections, symbols, "computeYMD")
    relocs = relocations(path, sections)
    if any(r["targetSection"] == leaf["section"] for r in relocs):
        raise ValueError("relocation targets the leaf")
    caller_relocs = [r for r in relocs if r["targetSection"] == caller["section"]]
    [call] = [r for r in caller_relocs if r["name"] == ".text.validJulianDay"]
    value, _, kind, binding, _, section, name = symbols[call["symbol"]]
    if (kind, binding, int(section), int(value, 16), name) != (
        "SECTION", "LOCAL", leaf["section"], leaf["sectionOffset"], ".text.validJulianDay"
    ):
        raise ValueError("PC32 does not resolve to the leaf's local section symbol")
    site = call["offset"] - 1
    start = caller["fileOffset"] + site
    opcode = raw[start:start + 5]
    leaf_body = raw[leaf["fileOffset"]:leaf["fileOffset"] + leaf["size"]]

    caller_base, leaf_base = 0x100000, 0x100140
    if caller_base % caller["alignment"] or leaf_base % leaf["alignment"]:
        raise ValueError("placement violates section alignment")
    displacement = leaf_base + int(value, 16) + call["addend"] - (caller_base + call["offset"])
    placed = opcode[:1] + displacement.to_bytes(4, "little", signed=True)
    remaining = [r for r in caller_relocs if r != call]
    incoming = [r for r in relocs if r["symbol"] == call["symbol"]]
    receipt = {
        "objectSha256": OBJECT_SHA256,
        "leaf": leaf,
        "caller": caller,
        "callSite": site,
        "callRelocation": call,
        "relocationSymbol": {"index": call["symbol"], "kind": kind, "binding": binding,
                             "section": int(section), "value": int(value, 16), "name": name},
        "unrelocatedBytes": opcode.hex(),
        "placement": {"callerBase": caller_base, "leafBase": leaf_base},
        "placedBytes": placed.hex(),
        "signedDisplacement": displacement,
        "returnAddress": caller_base + site + 5,
        "unresolvedCallerRelocations": remaining,
        "incomingReferences": incoming,
    }
    (out / "datetime-bag-binding.json").write_text(json.dumps(receipt, indent=2) + "\n")
    rows = ",\n  ".join(map(lean_relocation, remaining))
    audit = "\n".join(
        f"/-- info: '{name}' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n"
        f"#guard_msgs (whitespace := lax) in #print axioms {name}\n"
        for name in (
            "Silmaril.Elf.Corpus.SqliteJulianDay.Bag.validation",
            "Silmaril.Elf.Corpus.SqliteJulianDay.Bag.oneMember",
            "Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.flattened",
            "Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.placed_from_object",
            "Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.linkedCut",
        )
    )
    check_module(out, "JulianDayBagFixture", f"""module

import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Thms
import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Thms
meta import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Defs

open Silmaril.X86 (MState Word)
open Silmaril.Process (Memory)

open Silmaril.Elf.Corpus.SqliteJulianDay
open Silmaril.Elf.Corpus.SqliteJulianDay.Bag
open Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call

{lean_extent("leafExtent", "leaf", leaf)}
{lean_extent("callerExtent", "caller", caller)}
example : object.body = {list(leaf_body)} := by decide +kernel
example : callSite = {site} ∧ callRelocation = {lean_relocation(call)} := by decide +kernel
example : unresolvedRelocations = [
  {rows}] := by decide +kernel
example : unrelocated = #{list(opcode)} := by decide +kernel
example : placement.callerBase = {caller_base} ∧ placement.leafBase = {leaf_base} ∧
    pc32Value placement = {displacement} ∧ placedCall placement = some #{list(placed)} ∧
    continuation = {caller_base + site + 5} := by decide +kernel
example : placedCall ⟨0x100000, 0x100000000⟩ = none := by decide +kernel

private def initial (arg : Word) : MState where
  core := ⟨fun reg => if reg = .rsp then 0x200010 else if reg = .rdi then arg else 0,
    {caller_base + site}, ⟨none, none, none, none, none, none⟩, 0⟩
  memory := ⟨[⟨{caller_base + site}, 5, ⟨true, false, true⟩⟩,
    ⟨{leaf_base}, {len(leaf_body)}, ⟨true, false, true⟩⟩, ⟨0x200000, 16, ⟨true, true, false⟩⟩],
    Memory.install (Memory.install ∅ {caller_base + site} {list(placed)}) {leaf_base} {list(leaf_body)}⟩

private def returned (arg : Word) : Option (Word × Word × Word) := do
  let some mid := Silmaril.Machine.Execution.run (Silmaril.X86.Ext.stepOpt continuation) 5
    (initial arg) | none
  let .returned final := Silmaril.X86.Ext.step continuation mid | none
  some (final.core.read .rax, final.core.read .rsp, final.core.rip)

-- Executable smoke check on the extracted code. The symbolic path is proved in linkedCut.
#guard returned 464269060799999 == some (1, 0x200010, continuation) &&
    returned 0xffffffffffffffff == some (0, 0x200010, continuation)

{audit}
""")
    for module in (
        "Silmaril.Semantics.FunctionBag.Thms",
        "Silmaril.Elf.Corpus.SqliteJulianDay.Thms",
        "Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Defs",
        "Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.Bag",
        "Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Thms",
        "Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Defs",
        "Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.BagCall",
        "Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Thms",
    ):
        replay(module, out)
    print(f"Checked Julian-day bag and computeYMD call cut in {out}")


if __name__ == "__main__":
    main()
