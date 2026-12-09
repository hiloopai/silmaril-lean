#!/usr/bin/env python3
"""Pluggable offset proposals for `partition.py`. Every proposal is untrusted.

Each splitter writes a `silmaril.region-partition.proposals.v0` file of
function extents and, for the objdump splitters, cut offsets with kinds.
`partition.py` uses them only to split leaves inside sections; the validator
does not trust them.

Splitters:

* `functions`: the extent of every mapped, defined, positive-size `STT_FUNC`
  symbol (`.symtab` and `.dynsym`), with aliases merged. Extents carry no cuts;
  `partition.py` makes an extent that lies inside one section a `function`
  branch.
* `blocks`: within those function extents, cut at basic-block starts
  recovered from `objdump -Dzw -M intel`. This is the static convention of the
  read-only SQLite block census (hiloopai/silmaril-lean#7438). Blocks start at
  the function entry, at each direct branch target that is a decoded start
  in the same extent, and after each conditional branch and each call.
* `insns`: within those function extents, cut at every decoded instruction
  start.

The objdump splitters only propose cuts at instruction starts that objdump
reports. They decode no new instructions and certify neither a CFG nor any
semantics. Bytes outside function extents, such as `.plt` stubs and
inter-function padding, get no cuts.

Usage: propose.py {functions,blocks,insns} ELF [--objdump objdump] > proposals.json
"""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import elfmodel  # noqa: E402

SCHEMA = "silmaril.region-partition.proposals.v0"
DECODE = re.compile(r"^\s*([0-9a-f]+):\t([0-9a-f ]+?)\s*\t(.*)$")
TARGET = re.compile(r"^(?:[a-z]+\s+)?([0-9a-f]+)\s*(?:<.*>)?$")
CONDITIONAL = {"jo", "jno", "jb", "jnae", "jc", "jnb", "jae", "jnc", "jz", "je", "jnz", "jne",
               "jbe", "jna", "jnbe", "ja", "js", "jns", "jp", "jpe", "jnp", "jpo", "jl",
               "jnge", "jnl", "jge", "jle", "jng", "jnle", "jg", "jcxz", "jecxz", "jrcxz",
               "loop", "loope", "loopne", "loopz", "loopnz"}


def function_extents(elf):
    """Distinct `(file offset, length)` extents of mapped executable functions."""
    exec_secs = [s for s in elf.sections
                 if s.sh_type == 1 and s.flags & elfmodel.SHF_EXECINSTR and s.size]
    extents = {}
    skipped = {"undefined_or_empty": 0, "not_in_one_exec_section": 0, "not_file_mapped": 0}
    for sym in elf.symbols():
        if sym.kind != elfmodel.STT_FUNC:
            continue
        if not sym.size or sym.shndx == 0:
            skipped["undefined_or_empty"] += 1
            continue
        sec = [s for s in exec_secs if s.addr <= sym.value and sym.value + sym.size <= s.addr + s.size]
        if len(sec) != 1:
            skipped["not_in_one_exec_section"] += 1
            continue
        off = elf.vaddr_to_offset(sym.value, sym.size)
        if off is None or off != sec[0].offset + (sym.value - sec[0].addr):
            skipped["not_file_mapped"] += 1
            continue
        ext = extents.setdefault((off, sym.size), {"offset": off, "length": sym.size,
                                                   "vaddr": sym.value, "names": []})
        ext["names"].append(sym.name)
    return [extents[k] for k in sorted(extents)], skipped


def objdump(path, tool):
    env = {**os.environ, "LC_ALL": "C"}
    version = subprocess.run([tool, "--version"], check=True, text=True, capture_output=True,
                             env=env).stdout.splitlines()[0]
    out = subprocess.run([tool, "-Dzw", "-M", "intel", str(path)], check=True, text=True,
                         capture_output=True, env=env).stdout
    insns = {}
    for line in out.splitlines():
        m = DECODE.match(line)
        if not m:
            continue
        raw = bytes.fromhex(m[2].replace(" ", ""))
        text = " ".join(m[3].split("#", 1)[0].split())
        if raw and text and "(bad)" not in text and ".byte" not in text:
            insns.setdefault(int(m[1], 16), (len(raw), text))
    return insns, version


def walk(ext, insns):
    """Decoded instructions that tile a prefix of the extent, as (vaddr, size, text)."""
    cursor, stop, out = ext["vaddr"], ext["vaddr"] + ext["length"], []
    while cursor < stop:
        hit = insns.get(cursor)
        if hit is None or cursor + hit[0] > stop:
            break
        out.append((cursor, hit[0], hit[1]))
        cursor += hit[0]
    return out, stop - cursor


def block_starts(ext, seq):
    starts = {v for v, _, _ in seq}
    marks = {ext["vaddr"]}
    stats = {"indirect": 0, "validated_direct_targets": 0, "unresolved_direct_targets": 0}
    for pos, (_, _, text) in enumerate(seq):
        mnem, _, operand = text.partition(" ")
        mnem = mnem.lower()
        conditional = mnem in CONDITIONAL
        call = mnem.startswith("call")
        jump = mnem == "jmp"
        indirect = (call or jump or mnem.startswith("j")) and (
            "*" in operand or "[" in operand or
            re.fullmatch(r"(?:r(?:ip|[a-z0-9]+)|e[a-z0-9]+)", operand.strip()) is not None)
        if indirect:
            stats["indirect"] += 1
        elif conditional or jump or call:
            m = TARGET.search(operand.strip())
            if m:
                target = int(m[1], 16)
                if target in starts:
                    marks.add(target)
                    stats["validated_direct_targets"] += 1
                else:
                    stats["unresolved_direct_targets"] += 1
        if (conditional or call) and pos + 1 < len(seq):
            marks.add(seq[pos + 1][0])
    return marks, stats


def propose(kind, path, tool):
    blob = Path(path).read_bytes()
    elf = elfmodel.parse(blob)
    extents, skipped = function_extents(elf)
    cuts = {}
    out = {"schema": SCHEMA, "input_sha256": hashlib.sha256(blob).hexdigest(),
           "source": kind, "skipped_symbols": skipped}
    stats = {"function_extents": len(extents)}
    if kind in ("blocks", "insns"):
        insns, version = objdump(path, tool)
        out["decoder"] = {"command": f"{Path(tool).name} -Dzw -M intel", "version": version,
                          "role": "proposes cut offsets only"}
        totals = {"instructions": 0, "undecoded_tail_bytes": 0, "blocks": 0,
                  "indirect": 0, "validated_direct_targets": 0, "unresolved_direct_targets": 0}
        seen_blocks = set()
        for e in extents:
            seq, tail = walk(e, insns)
            totals["instructions"] += len(seq)
            totals["undecoded_tail_bytes"] += tail
            delta = e["offset"] - e["vaddr"]
            if kind == "insns":
                marks = {v for v, _, _ in seq}
            else:
                marks, s = block_starts(e, seq)
                for key, val in s.items():
                    totals[key] += val
                ordered = sorted(marks)
                stop = seq[-1][0] + seq[-1][1] if seq else e["vaddr"]
                for a, b in zip(ordered, ordered[1:] + [stop]):
                    if a < b:
                        seen_blocks.add((a, b))
            for v in marks:
                cuts.setdefault(v + delta, {"offset": v + delta,
                                            "kind": "block" if kind == "blocks" else "insn"})
        totals["blocks"] = len(seen_blocks)
        stats.update(totals)
    out["stats"] = stats
    out["cuts"] = [cuts[k] for k in sorted(cuts)]
    out["extents"] = [{"offset": e["offset"], "length": e["length"], "vaddr": e["vaddr"],
                       "name": "|".join(sorted(e["names"])), "kind": "function"}
                      for e in extents]
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("kind", choices=("functions", "blocks", "insns"))
    ap.add_argument("elf")
    ap.add_argument("--objdump", default="objdump")
    args = ap.parse_args()
    json.dump(propose(args.kind, args.elf, args.objdump), sys.stdout, sort_keys=True,
              separators=(",", ":"))
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
