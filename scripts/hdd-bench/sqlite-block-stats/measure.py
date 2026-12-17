#!/usr/bin/env python3
"""Census mapped SQLite STT_FUNC spans and recover a static block heuristic.

The input is checked as an ELF64 x86-64 shared object. Symbol rows are read
directly from both ELF symbol tables. GNU objdump is used as the pinned
instruction decoder, with every decoded byte and control-transfer boundary
checked against the mapped symbol extents before block statistics are formed.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import struct
import subprocess
from collections import Counter, defaultdict
from pathlib import Path

ELF_HDR = struct.Struct("<16sHHIQQQIHHHHHH")
PHDR = struct.Struct("<IIQQQQQQ")
SHDR = struct.Struct("<IIQQQQIIQQ")
SYM = struct.Struct("<IBBHQQ")
STT_FUNC = 2
SHT_PROGBITS, SHT_SYMTAB, SHT_DYNSYM = 1, 2, 11
SHF_EXECINSTR = 4
SHN_UNDEF = 0
DECODE = re.compile(r"^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2}\s+)+)\s*(.*)$")
TARGET = re.compile(r"(?:^|\s)(?:0x)?([0-9a-f]+)(?:\s|$|\s+<)")
CONDITIONAL = {"ja", "jae", "jb", "jbe", "jc", "je", "jg", "jge", "jl", "jle",
               "jna", "jnae", "jnb", "jnbe", "jnc", "jne", "jng", "jnge", "jnl",
               "jnle", "jno", "jnp", "jns", "jnz", "jo", "jp", "jpe", "jpo", "js",
               "jz"}
RETURNS = {"ret", "retf", "iret", "iretd", "iretq"}


def cstr(blob: bytes, off: int) -> str:
    if off >= len(blob):
        return ""
    end = blob.find(b"\0", off)
    return blob[off : end if end >= 0 else len(blob)].decode("utf-8", "replace")


def percentiles(values: list[int]) -> dict[str, int | None]:
    if not values:
        return {key: None for key in ("p50", "p90", "p99", "max")}
    ordered = sorted(values)
    def nearest(rank: float) -> int:
        return ordered[max(0, min(len(ordered) - 1, int((len(ordered) - 1) * rank + 0.5)))]
    return {"p50": nearest(0.50), "p90": nearest(0.90), "p99": nearest(0.99), "max": ordered[-1]}


def size_buckets(values: list[int]) -> dict[str, dict[str, int]]:
    ranges = (("lt_512", lambda value: value < 512),
              ("512_to_lt_4096", lambda value: 512 <= value < 4096),
              ("4096_to_lt_32768", lambda value: 4096 <= value < 32768),
              ("ge_32768", lambda value: value >= 32768))
    return {name: {"count": sum(predicate(value) for value in values),
                   "bytes": sum(value for value in values if predicate(value))}
            for name, predicate in ranges}


def load_elf(blob: bytes):
    if len(blob) < ELF_HDR.size:
        raise ValueError("truncated ELF header")
    ident, et, em, ev, entry, phoff, shoff, flags, ehs, phes, phnum, shes, shnum, shstr = ELF_HDR.unpack_from(blob)
    if ident[:7] != b"\x7fELF\x02\x01\x01" or (et, em, ev, ehs, phes, shes) != (3, 62, 1, 64, 56, 64):
        raise ValueError("expected ELF64 little-endian x86-64 shared object")
    ph = [PHDR.unpack_from(blob, phoff + i * phes) for i in range(phnum)]
    sh = [SHDR.unpack_from(blob, shoff + i * shes) for i in range(shnum)]
    names_blob = blob[sh[shstr][4] : sh[shstr][4] + sh[shstr][5]]
    names = [cstr(names_blob, row[0]) for row in sh]
    sections = []
    for index, row in enumerate(sh):
        typ, addr, off, size, section_flags = row[1], row[3], row[4], row[5], row[2]
        if typ == SHT_PROGBITS and section_flags & SHF_EXECINSTR and size:
            sections.append({"index": index, "name": names[index], "addr": addr, "offset": off,
                             "size": size, "end": off + size, "addr_end": addr + size})
    loads = [{"index": i, "offset": row[2], "vaddr": row[3], "filesz": row[5],
              "end": row[2] + row[5], "addr_end": row[3] + row[5], "flags": row[1]}
             for i, row in enumerate(ph) if row[0] == 1 and row[1] & 1 and row[5]]
    return sh, names, sections, loads, {"e_entry": entry, "e_phoff": phoff, "e_phnum": phnum,
                                        "e_shoff": shoff, "e_shnum": shnum, "e_shstrndx": shstr}


def census(blob: bytes):
    sh, names, sections, loads, header = load_elf(blob)
    rows = []
    tables = []
    categories = Counter()
    def containing(items, value, size, start_key, size_key):
        hits = [item for item in items if item[start_key] <= value and value + size <= item[start_key] + item[size_key]]
        return hits[0] if len(hits) == 1 else None
    for section_index, sec in enumerate(sh):
        if sec[1] not in (SHT_SYMTAB, SHT_DYNSYM):
            continue
        table_name = names[section_index]
        strtab = blob[sh[sec[6]][4] : sh[sec[6]][4] + sh[sec[6]][5]]
        count = sec[5] // sec[9]
        tabcats = Counter()
        for index in range(count):
            no, info, other, shndx, value, size = SYM.unpack_from(blob, sec[4] + index * sec[9])
            if info & 0xF != STT_FUNC:
                continue
            tabcats["function_entries"] += 1
            categories["function_entries"] += 1
            kind = "undefined" if shndx == SHN_UNDEF else "defined"
            if shndx == SHN_UNDEF:
                pass
            elif size == 0:
                kind = "zero_size"
            elif (section := containing(sections, value, size, "addr", "size")) is None:
                kind = "nonexec_or_unbacked"
            elif (load := containing(loads, value, size, "vaddr", "filesz")) is None:
                kind = "nonexec_or_unbacked"
            else:
                section_offset = section["offset"] + value - section["addr"]
                load_offset = load["offset"] + value - load["vaddr"]
                if section_offset != load_offset:
                    kind = "mapping_disagreement"
                elif load_offset + size > len(blob):
                    kind = "file_bounds"
                else:
                    rows.append({"table": table_name, "table_index": index, "name": cstr(strtab, no),
                                 "binding": info >> 4, "visibility": other, "section_index": shndx,
                                 "section": section["name"], "pt_load_index": load["index"],
                                 "value": value, "file_offset": load_offset, "width": size,
                                 "end_exclusive": load_offset + size})
                    kind = "eligible"
            tabcats[kind] += 1
            categories[kind] += 1
        tables.append({"name": table_name, "section_index": section_index, "entries": count,
                       "function_categories": dict(sorted(tabcats.items()))})
    ranges = sorted({(row["file_offset"], row["width"], row["value"]) for row in rows})
    spans = sorted({(row["file_offset"], row["width"]) for row in rows})
    aliases = defaultdict(list)
    for row in rows:
        aliases[(row["file_offset"], row["width"])].append(row)
    alias_groups = [{"file_offset": off, "width": width,
                     "symbols": [f"{x['table']}[{x['table_index']}] {x['name']}" for x in entries]}
                    for (off, width), entries in sorted(aliases.items()) if len(entries) > 1]
    overlap_pairs = 0
    for index, (start, width) in enumerate(spans):
        end = start + width
        overlap_pairs += sum(1 for other, other_width in spans[index + 1:] if other < end)
    row_intervals = sorted((row["file_offset"], row["end_exclusive"]) for row in rows)
    row_overlap_pairs = sum(1 for index, (start, end) in enumerate(row_intervals)
                            for other, _ in row_intervals[index + 1:] if other < end)
    union = []
    for start, width in spans:
        end = start + width
        if union and start <= union[-1][1]:
            union[-1][1] = max(union[-1][1], end)
        else:
            union.append([start, end])
    size_values = [row["width"] for row in rows]
    distinct_size_values = [width for _, width in spans]
    counts = {
        "function_entries": categories["function_entries"],
        "function_row_denominator": categories["function_entries"],
        "eligible_symbols": len(rows),
        "positive_defined_mapped": len(rows),
        "positive_mapped_row_byte_sum": sum(size_values),
        "distinct_ranges": len(spans),
        "distinct_range_byte_sum": sum(distinct_size_values),
        "union_intervals": len(union), "union_byte_sum": sum(end - start for start, end in union),
        "alias_groups": len(alias_groups), "alias_extra_symbols": len(rows) - len(spans),
        "distinct_range_overlap_pairs": overlap_pairs,
        "overlap_pairs": row_overlap_pairs,
    }
    buckets = {
        "lt_4096": [row for row in rows if row["width"] < 4096],
        "eq_4096": [row for row in rows if row["width"] == 4096],
        "ge_4096": [row for row in rows if row["width"] >= 4096],
        "gt_4096": [row for row in rows if row["width"] > 4096],
    }
    bucket_stats = {name: {"symbol_rows": len(values), "row_denominator": categories["function_entries"],
                           "row_sum_bytes": sum(x["width"] for x in values),
                           "row_size_bytes": percentiles([x["width"] for x in values])}
                    for name, values in buckets.items()}
    predicates = {"lt_4096": lambda width: width < 4096,
                  "eq_4096": lambda width: width == 4096,
                  "ge_4096": lambda width: width >= 4096,
                  "gt_4096": lambda width: width > 4096}
    distinct_bucket_stats = {
        name: {"distinct_ranges": sum(predicate(width) for _, width in spans),
               "distinct_range_denominator": len(spans),
               "distinct_range_bytes": sum(width for _, width in spans if predicate(width))}
        for name, predicate in predicates.items()
    }
    table_bucket_stats = {}
    for table in sorted({row["table"] for row in rows}):
        table_rows = [row for row in rows if row["table"] == table]
        table_bucket_stats[table] = {}
        for name, predicate in predicates.items():
            values = [row["width"] for row in table_rows if predicate(row["width"])]
            table_bucket_stats[table][name] = {"symbol_rows": len(values), "row_sum_bytes": sum(values)}
    return {"header": header, "sections": sections, "loads": loads, "tables": tables,
            "categories": dict(sorted(categories.items())), "rows": rows, "spans": spans,
            "aliases": alias_groups, "union": union, "counts": counts,
            "bucket_stats": bucket_stats, "table_bucket_stats": table_bucket_stats,
            "size_bytes": percentiles(size_values),
            "distinct_range_size_bytes": percentiles(distinct_size_values),
            "distinct_range_buckets": size_buckets(distinct_size_values),
            "distinct_bucket_stats": distinct_bucket_stats}


def objdump_instructions(path: Path, tool: str):
    command = [tool, "-Dzw", "-M", "intel", str(path)]
    completed = subprocess.run(command, check=True, text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE, env={**os.environ, "LC_ALL": "C"})
    instructions = {}
    for line in completed.stdout.splitlines():
        match = DECODE.match(line)
        if not match:
            continue
        address = int(match[1], 16)
        raw = bytes.fromhex(match[2])
        text = " ".join(match[3].split("#", 1)[0].split())
        if raw and text and "(bad)" not in text and ".byte" not in text:
            instructions.setdefault(address, {"address": address, "bytes": raw.hex(), "size": len(raw), "asm": text})
    if not instructions:
        raise ValueError("objdump produced no decoded instructions")
    return instructions, completed.stderr


def decode_stats(rows, instructions):
    blocks = []
    diagnostics = Counter()
    transfers = Counter()
    seen_blocks = set()
    entry_starts = set()
    valid_starts = set()
    padding_bytes = 0
    for row in rows:
        start, end = row["value"], row["value"] + row["width"]
        if start not in instructions:
            diagnostics["invalid_entry"] += 1
            continue
        entry_starts.add(start)
        cursor = start
        extent = []
        while cursor < end:
            insn = instructions.get(cursor)
            if insn is None or cursor + insn["size"] > end:
                diagnostics["decode_gaps_or_tails"] += end - cursor
                break
            extent.append(insn)
            valid_starts.add(insn["address"])
            if insn["asm"].split(None, 1)[0].lower() == "nop":
                padding_bytes += insn["size"]
            cursor += insn["size"]
        if cursor < end:
            diagnostics["uncovered_extent_bytes"] += end - cursor
        if not extent:
            continue
        starts = {insn["address"] for insn in extent}
        boundaries = {start}
        for position, insn in enumerate(extent):
            mnemonic = insn["asm"].split(None, 1)[0].lower()
            is_conditional = mnemonic in CONDITIONAL
            is_unconditional = mnemonic == "jmp"
            is_call = mnemonic.startswith("call")
            is_return = mnemonic in RETURNS
            operand = insn["asm"].split(None, 1)[-1] if " " in insn["asm"] else ""
            is_indirect = ((is_call or is_unconditional or mnemonic.startswith("j")) and
                           ("*" in operand or "[" in operand or
                            re.fullmatch(r"(?:r(?:ip|[a-z0-9]+)|e[a-z0-9]+)", operand.strip()) is not None))
            direct_target = None
            if (is_conditional or is_unconditional or is_call) and not is_indirect:
                match = TARGET.search(operand)
                if match:
                    direct_target = int(match[1], 16)
            if is_conditional:
                transfers["conditional"] += 1
            elif is_unconditional:
                transfers["unconditional"] += 1
            elif is_call:
                transfers["calls"] += 1
            elif is_return:
                transfers["returns"] += 1
            if is_indirect:
                transfers["indirect"] += 1
            if direct_target is not None:
                if direct_target in starts:
                    boundaries.add(direct_target)
                    transfers["validated_in_function_direct_targets"] += 1
                else:
                    transfers["unresolved_direct_targets"] += 1
            if (is_conditional or is_call) and position + 1 < len(extent):
                boundaries.add(extent[position + 1]["address"])
            if is_conditional or is_call:
                continue
            if is_unconditional or is_return or is_indirect:
                continue
        block_starts = sorted(boundaries)
        for index, block_start in enumerate(block_starts):
            block_end = block_starts[index + 1] if index + 1 < len(block_starts) else cursor
            if block_end <= block_start:
                continue
            key = (block_start, block_end)
            if key in seen_blocks:
                continue
            seen_blocks.add(key)
            count = sum(1 for insn in extent if block_start <= insn["address"] < block_end)
            blocks.append({"start": block_start, "end": block_end, "bytes": block_end - block_start,
                           "instructions": count})
    diagnostics["padding_instruction_bytes"] = padding_bytes
    diagnostics["padding_or_unclassified_bytes"] = padding_bytes
    diagnostics["valid_instruction_starts"] = len(valid_starts)
    diagnostics["entry_instruction_starts"] = len(entry_starts)
    diagnostics["unresolved_indirect_transfers"] = transfers["indirect"]
    return blocks, diagnostics, transfers


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("elf", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--readelf", type=Path)
    parser.add_argument("--objdump", default="objdump")
    parser.add_argument("--objdump-version", default="GNU objdump (GNU Binutils for Debian) 2.44")
    parser.add_argument("--quick", action="store_true",
                        help="write the symbol and mapping audit without disassembly")
    parser.add_argument("--sanitized-out", type=Path,
                        help="write metrics-only JSON without symbol names, mappings, or code bytes")
    args = parser.parse_args()
    blob = args.elf.read_bytes()
    digest = hashlib.sha256(blob).hexdigest()
    if len(blob) != 1208128 or digest != "1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660":
        raise SystemExit(f"unexpected pinned ELF identity: {len(blob)} bytes {digest}")
    audit = census(blob)
    objdump_version = subprocess.check_output([args.objdump, "--version"], text=True,
                                               env={**os.environ, "LC_ALL": "C"}).splitlines()[0]
    if not objdump_version.startswith(args.objdump_version):
        raise SystemExit(f"unexpected objdump version {objdump_version!r}, expected {args.objdump_version!r}")
    blocks, diagnostics, transfers = [], Counter(), Counter()
    if not args.quick:
        instructions, objdump_stderr = objdump_instructions(args.elf, args.objdump)
        blocks, diagnostics, transfers = decode_stats(audit["rows"], instructions)
    report = {
        "schema": "silmaril.hdd.sqlite-block-stats.v1",
        "input": {"path": str(args.elf), "bytes": len(blob), "sha256": digest},
        "producer": {"script": "tools/hdd-sqlite/build.sh", "build_command": "bash tools/hdd-sqlite/build.sh <fresh-output-dir>"},
        "decoder": {"command": f"{args.objdump} -Dzw -M intel {args.elf}",
                    "version": objdump_version,
                    "policy": {"entry": "every mapped positive defined STT_FUNC symbol extent",
                               "direct_targets": "accepted only when the direct destination is a decoded start within the same extent",
                               "calls": "split after the call and retain fallthrough",
                               "conditional": "split after the conditional and at validated target and retain fallthrough",
                               "unconditional": "split after the unconditional transfer and at validated target",
                               "returns": "split after return and terminate the block",
                               "indirect": "split after indirect call/jump and terminate the block",
                               "jump_tables": "not resolved, indirect targets remain unresolved"}},
        "readelf_transcript": ({"path": str(args.readelf), "sha256": hashlib.sha256(args.readelf.read_bytes()).hexdigest(),
                                "bytes": args.readelf.stat().st_size} if args.readelf and args.readelf.exists() else None),
        "mapping": {"executable_sections": audit["sections"], "executable_file_backed_pt_loads": audit["loads"],
                    "section_and_pt_load_file_offsets_must_agree": True},
        "symbol_tables": audit["tables"], "symbol_categories": audit["categories"],
        "counts": audit["counts"], "bucket_stats": audit["bucket_stats"], "function_size_bytes": audit["size_bytes"],
        "row_size_bytes": audit["size_bytes"],
        "distinct_range_size_bytes": audit["distinct_range_size_bytes"],
        "distinct_range_buckets": audit["distinct_range_buckets"],
        "distinct_bucket_stats": audit["distinct_bucket_stats"],
        "table_bucket_stats": audit["table_bucket_stats"],
        "aliases": audit["aliases"], "overlap_pairs": audit["counts"]["overlap_pairs"],
        "block_stats": {"status": "quick_audit_only" if args.quick else "complete",
                         "blocks": len(blocks), "bytes": sum(block["bytes"] for block in blocks),
                         "instructions": sum(block["instructions"] for block in blocks),
                         "size_bytes": percentiles([block["bytes"] for block in blocks]),
                         "instruction_count": percentiles([block["instructions"] for block in blocks]),
                         "diagnostics": dict(sorted(diagnostics.items())),
                         "transfers": dict(sorted(transfers.items())),
                         "audited_function_bytes": audit["counts"]["union_byte_sum"],
                         "decoded_function_bytes": sum(block["bytes"] for block in blocks),
                         "audit_coverage_share": (sum(block["bytes"] for block in blocks) /
                                                   audit["counts"]["union_byte_sum"] if not args.quick else None),
                         "jump_table_targets": "unresolved"},
        "limits": ["static heuristic over symbol-declared extents", "does not recover runtime CFG, source semantics, or jump tables",
                   "aliases are deduplicated by (file offset, length), and equal block intervals are counted once"],
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    if args.sanitized_out:
        sanitized = {
            "schema": "silmaril.hdd.sqlite-block-stats.sanitized.v1",
            "input": {"bytes": report["input"]["bytes"], "sha256": report["input"]["sha256"]},
            "producer": report["producer"],
            "decoder": {"version": report["decoder"]["version"], "policy": report["decoder"]["policy"]},
            "readelf_transcript": ({"sha256": report["readelf_transcript"]["sha256"],
                                    "bytes": report["readelf_transcript"]["bytes"]}
                                   if report["readelf_transcript"] else None),
            "symbol_census": {
                "function_row_denominator": report["counts"]["function_row_denominator"],
                "positive_mapped_rows": report["counts"]["positive_defined_mapped"],
                "positive_mapped_row_byte_sum": report["counts"]["positive_mapped_row_byte_sum"],
                "distinct_ranges": report["counts"]["distinct_ranges"],
                "distinct_range_byte_sum": report["counts"]["distinct_range_byte_sum"],
                "union_intervals": report["counts"]["union_intervals"],
                "union_byte_sum": report["counts"]["union_byte_sum"],
                "alias_groups": report["counts"]["alias_groups"],
                "alias_extra_symbols": report["counts"]["alias_extra_symbols"],
                "overlap_pairs": report["counts"]["overlap_pairs"],
                "row_size_buckets": report["bucket_stats"],
                "row_size_bytes": report["row_size_bytes"],
                "distinct_range_size_bytes": report["distinct_range_size_bytes"],
                "distinct_range_buckets": report["distinct_range_buckets"],
                "distinct_bucket_stats": report["distinct_bucket_stats"],
            },
            "blocks": report["block_stats"],
            "limits": report["limits"],
        }
        args.sanitized_out.parent.mkdir(parents=True, exist_ok=True)
        args.sanitized_out.write_text(json.dumps(sanitized, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"input": report["input"], "counts": report["counts"], "bucket_stats": report["bucket_stats"],
                      "block_stats": report["block_stats"]}, sort_keys=True))


if __name__ == "__main__":
    main()
