#!/usr/bin/env python3
"""Build the SQLite census explorer's versioned JSON and its single-file HTML viewer.

Every row comes from a public archive or a pinned commit of this repository. The script
re-derives the numbers it can (the per-file census from the public SQLite source archive,
the ELF function rows from #7434's manifest, the all-size function and static block census
that `blocks.py` reproduces from #7438, the Lean store source sizes from #7424's tree) and
fails if they disagree with the totals the measurements state. Output is deterministic: no
timestamps, sorted keys, sorted rows.

    python3 -I tools/sqlite-census-explorer/build.py \
        --sqlite-src-zip /path/to/sqlite-src-3540100.zip \
        --blocks build/sqlite-census-explorer/blocks.v1.json --out build/sqlite-census-explorer

Writes `census.v2.json`, `telemetry.v1.json` (optional Lean telemetry, separate so it can be
refreshed without touching the census) and `index.html` (both JSON documents embedded).
Without `--blocks` the ELF tab is #7434's < 4096 subset and basic blocks stay pending.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent

SCHEMA = "silmaril.sqlite-census-explorer.v2"
TELEMETRY_SCHEMA = "silmaril.sqlite-census-explorer.lean-telemetry.v1"
BLOCKS_SCHEMA = "silmaril.sqlite-census-explorer.elf-blocks.v1"

# Public upstream archive and its identity (stated in #7433; re-verified by this script).
SRC_ZIP_NAME = "sqlite-src-3540100.zip"
SRC_ZIP_URL = "https://sqlite.org/2026/sqlite-src-3540100.zip"
SRC_ZIP_SHA256 = "387e7f6cad4797b17848c07d453dc6606917bb356a6cfe5a3abafd38c240c71b"
SRC_ZIP_BYTES = 14_899_528
SOURCE_ID = "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"
CHECKIN = "555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"

# Pinned repository commits (heads of the measurement pull requests when this was built).
MAIN = {"pr": None, "branch": "main", "commit": "32f14702a10cd4995d6cb716f5395f1a04cebfa4"}
# #7433 merged as 32f14702 on main.
PR_CENSUS = {"pr": 7433, "branch": "main", "commit": MAIN["commit"], "merged": True}
PR_FUNCTIONS = {"pr": 7434, "branch": "codex/hdd-sqlite-function-eligibility",
                "commit": "1a7b78b7066cc92e4c0944cdc559e87286c0a616"}
PR_STORE = {"pr": 7424, "branch": "codex/hdd-sqlite-integration",
            "commit": "b7c97a38d75bce61a9449d8a6f66e3d5a837349b"}  # store tree identical to 8dcc5007, which #7433 cites
PR_BENCH = {"pr": 7428, "branch": "codex/hdd-sqlite-one-leaf-bench",
            "commit": "740e01bb1dedc177eca0a7f26a267687e49d0a91"}
MAIN_PREPROCESS = MAIN

ELF_SHA256 = "1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660"
ELF_BYTES = 1_208_128

BUCKETS = [(512, "< 512 B"), (4096, "512 B – < 4 KiB"), (32768, "4 KiB – < 32 KiB"),
           (131072, "32 KiB – < 128 KiB"), (1 << 20, "128 KiB – < 1 MiB"), (None, ">= 1 MiB")]


def fail(message: str) -> None:
    sys.exit(f"build.py: {message}")


def check(name: str, got: object, want: object, checks: list[dict]) -> None:
    if got != want:
        fail(f"{name}: recomputed {got!r}, the source states {want!r}")
    checks.append({"check": name, "value": got, "result": "match"})


def git_show(commit: str, path: str) -> bytes:
    return subprocess.run(["git", "-C", str(REPO), "show", f"{commit}:{path}"],
                          check=True, capture_output=True).stdout


def git_ls_tree(commit: str, path: str) -> list[tuple[int, str]]:
    out = subprocess.run(["git", "-C", str(REPO), "ls-tree", "-r", "--long", commit, path],
                         check=True, capture_output=True, text=True).stdout
    rows = []
    for line in out.splitlines():
        meta, name = line.split("\t", 1)
        rows.append((int(meta.split()[3]), name))
    return rows


def bucket(size: int) -> str:
    for limit, label in BUCKETS:
        if limit is None or size < limit:
            return label
    raise AssertionError


def fossil_unescape(text: str) -> str:
    return re.sub(r"\\(.)", lambda m: {"s": " ", "n": "\n", "\\": "\\"}[m.group(1)], text)


def source_files(zip_path: Path, checks: list[dict]) -> dict:
    data = zip_path.read_bytes()
    check("source archive bytes", len(data), SRC_ZIP_BYTES, checks)
    check("source archive SHA-256", hashlib.sha256(data).hexdigest(), SRC_ZIP_SHA256, checks)
    archive = zipfile.ZipFile(zip_path)
    prefix = "sqlite-src-3540100/"
    check("manifest.uuid", archive.read(prefix + "manifest.uuid").decode().strip(), CHECKIN, checks)
    rows, verified = [], 0
    for line in archive.read(prefix + "manifest").decode().splitlines():
        if not line.startswith("F "):
            continue
        parts = line.split(" ")
        path, digest = fossil_unescape(parts[1]), parts[2]
        perm = parts[3] if len(parts) > 3 else ""
        body = archive.read(prefix + path)
        algo = "sha3_256" if len(digest) == 64 else "sha1"
        if hashlib.new(algo, body).hexdigest() != digest:
            fail(f"{path}: Fossil checksum mismatch")
        verified += 1
        top = path.split("/", 1)[0] if "/" in path else "(root)"
        name = path.rsplit("/", 1)[-1]
        ext = name.rsplit(".", 1)[-1].lower() if "." in name[1:] else "(none)"
        rows.append({"path": path, "top_dir": top, "ext": ext, "bytes": len(body),
                     "kind": {"x": "executable", "l": "symlink"}.get(perm, "regular"),
                     "bucket": bucket(len(body)),
                     "test_db": path.startswith("test/") and path.endswith(".db")})
    rows.sort(key=lambda r: r["path"])
    total = sum(r["bytes"] for r in rows)
    lt512 = [r for r in rows if r["bytes"] < 512]
    lt4k = [r for r in rows if r["bytes"] < 4096]
    check("F-record files", len(rows), 2287, checks)
    check("F-record checksums verified", verified, 2287, checks)
    check("F-record bytes", total, 112_957_738, checks)
    check("executable files", sum(r["kind"] == "executable" for r in rows), 24, checks)
    check("symlinks", sum(r["kind"] == "symlink" for r in rows), 0, checks)
    check("files < 512 B", len(lt512), 37, checks)
    check("bytes in files < 512 B", sum(r["bytes"] for r in lt512), 11_019, checks)
    check("files < 4096 B", len(lt4k), 1059, checks)
    check("bytes in files < 4096 B", sum(r["bytes"] for r in lt4k), 2_264_208, checks)
    check("test/*.db files", sum(r["test_db"] for r in rows), 10, checks)
    check("test/*.db bytes", sum(r["bytes"] for r in rows if r["test_db"]), 65_627_648, checks)
    stated = {"< 512 B": (37, 11_019), "512 B – < 4 KiB": (1022, 2_253_189),
              "4 KiB – < 32 KiB": (1018, 11_340_903), "32 KiB – < 128 KiB": (151, 9_135_653),
              "128 KiB – < 1 MiB": (46, 14_080_672), ">= 1 MiB": (13, 76_136_302)}
    for label, want in stated.items():
        got = [r["bytes"] for r in rows if r["bucket"] == label]
        check(f"bucket {label} (files, bytes)", [len(got), sum(got)], list(want), checks)
    # Directory and C/header census added to #7433 before it merged.
    dirs = {"test": (1303, 87_948_787), "ext": (654, 13_187_650), "src": (154, 8_641_510),
            "autosetup": (22, 1_140_484), "tool": (95, 1_028_041), "art": (6, 471_575),
            "(root)": (15, 234_902), "doc": (13, 140_069), "autoconf": (15, 87_262),
            "mptest": (6, 58_620), "contrib": (1, 18_818), ".fossil-settings": (3, 20)}
    check("top-level directories", sorted({r["top_dir"] for r in rows}), sorted(dirs), checks)
    for top, want in dirs.items():
        got = [r["bytes"] for r in rows if r["top_dir"] == top]
        check(f"directory {top} (files, bytes)", [len(got), sum(got)], list(want), checks)
    check(".c files", sum(r["ext"] == "c" for r in rows), 317, checks)
    check(".h files", sum(r["ext"] == "h" for r in rows), 42, checks)
    check("src/ .c files (non-test*)", sum(r["ext"] == "c" and r["top_dir"] == "src"
          and not r["path"].split("/")[-1].startswith("test") for r in rows), 81, checks)
    check("ext/ .c bytes", sum(r["bytes"] for r in rows if r["ext"] == "c" and r["top_dir"] == "ext"),
          5_096_893, checks)
    return {
        "id": "source_files", "title": "SQLite 3.54.1 source files (Fossil F records)",
        "status": "merged-repository",
        "provenance": {**PR_CENSUS, "path": "docs/projects/hdd-sqlite-source-sizes.md",
                       "method": "Rows re-derived from the public source archive's Fossil "
                                 "manifest F records, each file's SHA3-256/SHA1 checked; totals "
                                 "must equal those #7433 states (merged on main as 32f14702)."},
        "scope": "Fossil-tracked files of the full source tree (not the vendored amalgamation). "
                 "manifest, manifest.tags and manifest.uuid are export metadata, not F records. "
                 "test_db marks the 10 test/*.db files (65,627,648 B) #7433 calls fuzz databases "
                 "(8 are fuzzdata1-8.db; the others are dbfuzz2-seed1.db and sessionfuzz-data1.db, "
                 "not fuzzdata9/10 as its directory note says); "
                 "its excluding-them bucket table lists 13,852,544 B (128 KiB – < 1 MiB) and "
                 "10,768,566 B (>= 1 MiB), where these rows give 13,822,624 B and 10,770,286 B "
                 "(same total, 47,330,090 B).",
        "units": {"bytes": "raw file bytes"},
        "summary": {"files": len(rows), "bytes": total,
                    "lt_512": {"files": len(lt512), "bytes": sum(r["bytes"] for r in lt512)},
                    "lt_4096": {"files": len(lt4k), "bytes": sum(r["bytes"] for r in lt4k)}},
        "columns": ["path", "top_dir", "ext", "bytes", "bucket", "kind", "test_db"],
        "rows": rows,
    }


def elf_functions(checks: list[dict]) -> dict:
    path = "scripts/hdd-bench/sqlite-functions/eligible-ranges.json"
    doc = json.loads(git_show(PR_FUNCTIONS["commit"], path))
    check("function manifest schema", doc["schema"], "silmaril.hdd.sqlite.function-ranges.v1", checks)
    check("function manifest ELF SHA-256", doc["input"]["sha256"], ELF_SHA256, checks)
    check("function manifest ELF bytes", doc["input"]["bytes"], ELF_BYTES, checks)
    rows = []
    for r in doc["ranges"]:
        off, width = r["file_offset"], r["width"]
        end = off + width
        if end != r["end_exclusive"]:
            fail(f"{r['name']}: end_exclusive disagrees with offset + width")
        rows.append({"name": r["name"], "table": r["table"], "symbol_index": r["index"],
                     "section": r["section"], "pt_load_index": r["pt_load_index"],
                     "file_offset": off, "width": width, "end_exclusive": end,
                     "sector_4k": off // 4096, "crosses_4k": off // 4096 != (end - 1) // 4096,
                     "leaf_32k": off // 32768, "crosses_32k": off // 32768 != (end - 1) // 32768})
    rows.sort(key=lambda r: (r["file_offset"], r["width"], r["table"], r["symbol_index"]))
    distinct = {(r["file_offset"], r["width"]) for r in rows}
    counts = doc["counts"]
    check("eligible symbol rows", len(rows), counts["eligible_symbols"], checks)
    check("eligible symbol rows (doc)", len(rows), 1873, checks)
    check("symbol byte sum", sum(r["width"] for r in rows), counts["symbol_byte_sum"], checks)
    check("distinct ranges", len(distinct), counts["distinct_ranges"], checks)
    check("distinct range bytes", sum(w for _, w in distinct), counts["distinct_range_byte_sum"], checks)
    def crossed(width: int) -> int:
        return sum((r["end_exclusive"] - 1) // width - r["file_offset"] // width for r in rows)
    check("4 KiB boundaries crossed (all symbol rows)", crossed(4096), counts["sector_crossings_4KiB"], checks)
    check("32 KiB boundaries crossed (all symbol rows)", crossed(32768), counts["leaf_crossings_32KiB"], checks)
    union: list[list[int]] = []
    for off, width in sorted(distinct):
        if union and off <= union[-1][1]:
            union[-1][1] = max(union[-1][1], off + width)
        else:
            union.append([off, off + width])
    check("union intervals", len(union), counts["union_intervals"], checks)
    check("union bytes", sum(z - a for a, z in union), counts["union_byte_sum"], checks)
    return {
        "id": "elf_functions", "title": "Mapped ELF function symbols (< 4096 subset, #7434)",
        "status": "measured-open-pr",
        "provenance": {**PR_FUNCTIONS, "path": path,
                       "method": "Rows copied from #7434's committed range manifest (names, symbol "
                                 "table/index, section, file offsets, widths); sector/leaf columns "
                                 "derived here. No bytes are included."},
        "scope": f"Pinned libsqlite3.so ({ELF_BYTES:,} B, SHA-256 {ELF_SHA256}). Defined STT_FUNC "
                 "symbols from .dynsym and .symtab with 0 < st_size < 4096 inside one executable "
                 "section and PT_LOAD. Excluded: 126 undefined, 6 zero-size, 23 with st_size >= 4096 "
                 "(their names are not in the manifest).",
        "units": {"file_offset": "byte offset in the ELF file", "width": "bytes (st_size)",
                  "sector_4k": "file_offset // 4096", "leaf_32k": "file_offset // 32768"},
        "summary": {k: counts[k] for k in sorted(counts)},
        "exclusions": doc["exclusion_categories"],
        "columns": ["name", "table", "symbol_index", "section", "file_offset", "width",
                    "end_exclusive", "sector_4k", "crosses_4k", "leaf_32k", "crosses_32k"],
        "rows": rows,
    }


PR_BLOCKS = {"pr": 7438, "branch": "codex/hdd-sqlite-block-stats",
             "commit": "e4a9c67cf3798d45965cae889fb3ae76026593b2"}


def elf_all_sizes(blocks: dict, subset: dict, checks: list[dict]) -> tuple[dict, dict]:
    """#7438's all-size function census and its static blocks, as reproduced by blocks.py."""
    if blocks.get("schema") != BLOCKS_SCHEMA:
        fail(f"blocks JSON schema must be {BLOCKS_SCHEMA}")
    if blocks["provenance"]["commit"] != PR_BLOCKS["commit"] or blocks["elf"]["sha256"] != ELF_SHA256:
        fail("blocks JSON is not from the pinned #7438 commit and ELF")
    checks.extend({**c, "check": "#7438 " + c["check"]} for c in blocks["checks"])
    rows = []
    for r in blocks["functions"]:
        off, end = r["file_offset"], r["end_exclusive"]
        rows.append({**r, "sector_4k": off // 4096, "crosses_4k": off // 4096 != (end - 1) // 4096,
                     "leaf_32k": off // 32768, "crosses_32k": off // 32768 != (end - 1) // 32768})
    key = lambda r: (r["table"], r["symbol_index"], r["name"], r["file_offset"], r["width"])
    small = sorted(key(r) for r in rows if r["width"] < 4096)
    check("#7438 < 4096 rows equal #7434 rows (table, index, name, offset, width)",
          small == sorted(key(r) for r in subset["rows"]), True, checks)
    big = [r for r in rows if r["width"] > 4096]
    check("rows > 4096", len(big), 23, checks)
    check("distinct ranges > 4096", len({(r["file_offset"], r["width"]) for r in big}), 22, checks)
    check("max width", max(r["width"] for r in rows), 42_827, checks)
    sm = blocks["summary"]
    check("union bytes (not the row sum)", sm["union_bytes"], 852_589, checks)
    check("declared bytes, all rows", sum(r["width"] for r in rows), 914_851, checks)
    scope = (f"Pinned libsqlite3.so ({ELF_BYTES:,} B, SHA-256 {ELF_SHA256}). Every defined, "
             "positive-size STT_FUNC row of .dynsym and .symtab wholly inside one executable "
             "section and one file-backed executable PT_LOAD with agreeing offsets: 1,896 of 2,028 "
             "function entries (126 undefined, 6 zero-size excluded). Rows < 4096 equal #7434's "
             "1,873 rows. 23 rows are > 4096 (22 distinct ranges, max 42,827 B); none is exactly "
             "4096. Rows declare 914,851 B in total; aliases collapse them to 1,617 distinct ranges "
             "whose union is 852,589 B (#7438's document calls 852,589 the set's declared bytes; "
             "it is the union).")
    provenance = {**PR_BLOCKS, "path": "scripts/hdd-bench/sqlite-block-stats/measure.py",
                  "method": "measure.py from the pinned commit, rerun by tools/sqlite-census-explorer/"
                            "blocks.py over a fresh tools/hdd-sqlite/build.sh ELF ("
                            + blocks["decoder"]["version"] + "); every metric #7438's document "
                            "states was matched. Names, offsets, widths and counts only."}
    functions = {
        "id": "elf_functions", "title": "Mapped ELF function symbols (all sizes)",
        "status": "measured-open-pr", "provenance": provenance, "scope": scope,
        "units": {"file_offset": "byte offset in the ELF file", "width": "bytes (st_size)",
                  "blocks": "static heuristic blocks in this extent",
                  "instructions": "decoded instructions in this extent",
                  "sector_4k": "file_offset // 4096", "leaf_32k": "file_offset // 32768"},
        "summary": {k: sm[k] for k in ("positive_defined_mapped_rows", "rows_lt_4096", "rows_eq_4096",
                                       "rows_gt_4096", "distinct_ranges_gt_4096", "max_function_width",
                                       "declared_bytes_all_rows", "declared_bytes_gt_4096",
                                       "distinct_ranges", "union_intervals", "union_bytes")},
        "exclusions": blocks["exclusions"],
        "columns": ["name", "table", "symbol_index", "section", "size_bucket", "file_offset", "width",
                    "end_exclusive", "blocks", "instructions", "max_block_bytes", "indirect_transfers",
                    "sector_4k", "crosses_4k", "leaf_32k", "crosses_32k"],
        "rows": sorted(rows, key=lambda r: (r["file_offset"], r["width"], r["table"], r["symbol_index"])),
    }
    block_rows = blocks["blocks"]
    basic = {
        "id": "basic_blocks", "title": "Recovered static basic blocks",
        "status": "measured-open-pr", "provenance": provenance,
        "scope": "Static symbol-guided heuristic over the 1,617 distinct function extents (aliases and "
                 "equal block intervals counted once). Direct targets are accepted only at a decoded "
                 "start inside the same extent; calls keep fallthrough; returns and indirect transfers "
                 "end a block. Unresolved: " + f"{sm['unresolved_indirect_transfers']:,} indirect "
                 f"transfers (and jump tables), {sm['unresolved_direct_targets']:,} direct targets "
                 "outside the extent. Not a runtime or canonical CFG; no source semantics. "
                 f"{sm['nop_padding_bytes']:,} B are NOP padding decoded as instructions.",
        "units": {"file_offset": "byte offset of the block start in the ELF file",
                  "bytes": "block length", "instructions": "decoded instructions in the block"},
        "summary": {k: sm[k] for k in ("blocks", "union_bytes", "valid_instruction_starts",
                                       "validated_in_function_direct_targets", "unresolved_direct_targets",
                                       "unresolved_indirect_transfers", "nop_padding_bytes")},
        "columns": ["file_offset", "bytes", "instructions"],
        "rows": block_rows,
    }
    return functions, basic


def lean_store(checks: list[dict]) -> dict:
    tree = git_ls_tree(PR_STORE["commit"], "examples/lean-hdd-sqlite/stores/4096/Generated/")
    source = {}
    for size, name in tree:
        if name.endswith(".lean"):
            source[Path(name).stem] = size
    doc = git_show(PR_CENSUS["commit"], "docs/projects/hdd-sqlite-source-sizes.md").decode()
    olean, sectors = {}, {}
    for line in doc.splitlines():
        m = re.match(r"^\| `(Leaf_\d+)` \| ([\d,]+) \| (\d+) \| [\d,]+ \|$", line)
        if m:
            olean[m.group(1)], sectors[m.group(1)] = int(m.group(2).replace(",", "")), int(m.group(3))
        m = re.match(r"^\| `(Tile_\d+_\d+|S4096L32768)`(?: \(root\))? \| (\S+) \| ([\d,]+) \| (\d+) \|$", line)
        if m:
            key = "SqliteS4096" if m.group(1) == "S4096L32768" else m.group(1)
            olean[key], sectors[key] = int(m.group(3).replace(",", "")), int(m.group(4))
    rows = []
    for module in sorted(source):
        kind = "root" if module == "SqliteS4096" else module.split("_", 1)[0].lower()
        kind = {"tile": "branch"}.get(kind, kind)
        rows.append({"module": module, "kind": kind, "source_bytes": source[module],
                     "olean_bytes": olean.get(module), "olean_sectors_4k": sectors.get(module)})
    leaves = [r for r in rows if r["kind"] == "leaf"]
    check("Lean store modules", len(rows), 51, checks)
    check("Lean store leaves", len(leaves), 37, checks)
    check("Lean leaf source bytes", sum(r["source_bytes"] for r in leaves), 2_710_577, checks)
    check("Lean store source bytes", sum(r["source_bytes"] for r in rows), 2_753_106, checks)
    check("Lean modules with .olean size", sum(r["olean_bytes"] is not None for r in rows), 51, checks)
    check("Lean .olean bytes", sum(r["olean_bytes"] for r in rows), 2_655_128, checks)
    return {
        "id": "lean_store", "title": "Lean HDD store modules (32 KiB leaves, 4 KiB sectors)",
        "status": "measured-open-pr",
        "provenance": {"source_bytes": {**PR_STORE, "path": "examples/lean-hdd-sqlite/stores/4096/Generated/",
                                        "method": "git ls-tree -r --long"},
                       "olean_bytes": {**PR_CENSUS, "path": "docs/projects/hdd-sqlite-source-sizes.md",
                                       "method": "Per-module table #7433 reproduced with bench.sh at "
                                                 f"{PR_BENCH['commit'][:10]} (module S4096L32768 = SqliteS4096)."}},
        "scope": f"Generated store for the pinned ELF ({ELF_BYTES:,} B), fanout 4, hierarchical layout.",
        "units": {"source_bytes": "raw .lean bytes", "olean_bytes": "raw .olean bytes",
                  "olean_sectors_4k": "ceil(olean_bytes / 4096)"},
        "summary": {"modules": len(rows), "leaves": len(leaves),
                    "source_bytes": sum(r["source_bytes"] for r in rows),
                    "olean_bytes": sum(r["olean_bytes"] for r in rows)},
        "columns": ["module", "kind", "source_bytes", "olean_bytes", "olean_sectors_4k"],
        "rows": rows,
    }


def preprocessing(checks: list[dict]) -> dict:
    base = "corpus/sqlite/semantic-inputs/3.54.1/default/x86_64/O2/build-queries"
    meta = json.loads(git_show(MAIN_PREPROCESS["commit"], f"{base}/preprocessing.json"))
    tu = git_show(MAIN_PREPROCESS["commit"], f"{base}/translation-unit.i")
    src = git_show(MAIN_PREPROCESS["commit"],
                   "corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c")
    check("translation unit SHA-256", hashlib.sha256(tu).hexdigest(), meta["translation_unit_sha256"], checks)
    check("amalgamation sqlite3.c bytes", len(src), 9_582_521, checks)
    flags = [a for a in meta["command"] if a.startswith(("-O", "-D", "-f", "-g"))]
    row = {"input": "sqlite3.c (amalgamation)", "input_bytes": len(src),
           "input_lines": src.count(b"\n"), "output": "translation-unit.i",
           "output_bytes": len(tu), "output_lines": tu.count(b"\n"),
           "compiler": meta["compiler"], "flags": " ".join(flags)}
    return {
        "id": "preprocessing", "title": "Preprocessing sizes",
        "status": "merged-repository",
        "provenance": {**MAIN_PREPROCESS, "path": f"{base}/preprocessing.json",
                       "method": "Sizes of the committed amalgamation and its committed "
                                 "preprocessed translation unit; SHA-256 checked against the receipt."},
        "scope": meta["scope"] + " GCC, not Clang; this corpus build is not the HDD pilot ELF.",
        "units": {"input_bytes": "raw bytes", "output_bytes": "raw bytes", "*_lines": "newline count"},
        "columns": ["input", "input_bytes", "input_lines", "output", "output_bytes",
                    "output_lines", "compiler", "flags"],
        "rows": [row],
    }


def pending(id_: str, title: str, needs: str) -> dict:
    return {"id": id_, "title": title, "status": "pending", "provenance": None,
            "scope": needs, "units": {}, "columns": [], "rows": []}


def telemetry() -> dict:
    path = "scripts/hdd-bench/sqlite-one-leaf/timings.jsonl"
    lines = git_show(PR_BENCH["commit"], path).decode().splitlines()
    header = json.loads(lines[0])
    keep_header = {k: header[k] for k in ("toolchain", "lean_commit", "generator_commit",
                                          "integration_commit", "elf_sha256", "elf_bytes",
                                          "lean_j_flag_note", "rss_note", "shared_deps_note")}
    allowed = re.compile(r"^(kind|config|page_size|leaf_bytes|fanout|layout|modules|leaves|branches|"
                         r"root_height|leaf_height|nonzero_pages|source_bytes_total|olean_bytes_total|"
                         r"padding_pages|zero_tail_bytes|sample|phase|pool|lean_j|branch_level|module|"
                         r"cache|tactic|exit|wall_s.*|serial_total_s|parallel_.*|per_leaf_.*|"
                         r".*rss.*|note)$")
    rows = []
    for line in lines[1:]:
        record = json.loads(line)
        rows.append({k: v for k, v in record.items() if allowed.match(k)})
    return {
        "schema": TELEMETRY_SCHEMA, "census_schema": SCHEMA,
        "status": "measured-open-pr",
        "provenance": {**PR_BENCH, "path": path},
        "scope": "Lean generate/build/import/proof timings for the pinned ELF's HDD stores. "
                 "OS-cache-warm imports; RSS is per-process peak. Optional: the census does not depend on it.",
        "units": {"wall_s": "seconds", "*_rss_*": "MiB", "*_bytes*": "bytes"},
        "run": keep_header,
        "rows": rows,
    }


def dump(value: object) -> str:
    return json.dumps(value, indent=1, sort_keys=True, ensure_ascii=False) + "\n"


def embed(value: object) -> str:
    text = json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return text.replace("<", "\\u003c").replace(">", "\\u003e").replace("&", "\\u0026")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--sqlite-src-zip", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--telemetry", type=Path, help="use this telemetry JSON instead of #7428's")
    parser.add_argument("--blocks", type=Path,
                        help="blocks.py output; without it the ELF tab is #7434's < 4096 subset "
                             "and basic blocks stay pending")
    args = parser.parse_args()

    checks: list[dict] = []
    subset = elf_functions(checks)
    if args.blocks:
        functions, basic = elf_all_sizes(json.loads(args.blocks.read_text()), subset, checks)
    else:
        functions = subset
        basic = pending("basic_blocks", "Recovered static basic blocks",
                        "Pending in this build: run blocks.py (#7438) and pass --blocks.")
    datasets = [
        source_files(args.sqlite_src_zip, checks),
        functions,
        basic,
        preprocessing(checks),
        lean_store(checks),
        pending("c_declarations", "Raw C declarations and functions",
                "Pending: no durable per-declaration census of the SQLite 3.54.1 sources exists yet."),
        pending("clang_ast", "Clang AST nodes",
                "Pending: no durable, verified Clang AST node census for SQLite 3.54.1 exists yet; "
                "no Clang data is shown."),
    ]
    census = {
        "schema": SCHEMA,
        "identity": {
            "version": "3.54.1", "source_id": SOURCE_ID, "fossil_checkin": CHECKIN,
            "archive": {"name": SRC_ZIP_NAME, "url": SRC_ZIP_URL, "bytes": SRC_ZIP_BYTES,
                        "sha256": SRC_ZIP_SHA256},
            "amalgamation": {"path": "corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c",
                             "bytes": 9_582_521,
                             "sha256": "0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52"},
            "elf": {"producer": "tools/hdd-sqlite/build.sh", "bytes": ELF_BYTES, "sha256": ELF_SHA256},
        },
        "status_legend": {
            "merged-repository": "In a commit on main.",
            "measured-open-pr": "Measured and committed on an open pull request's branch; not merged.",
            "pending": "No verified artifact yet; no rows are shown.",
        },
        "checks": checks,
        "datasets": datasets,
    }
    tele = json.loads(args.telemetry.read_text()) if args.telemetry else telemetry()
    if tele.get("schema") != TELEMETRY_SCHEMA:
        fail(f"telemetry schema must be {TELEMETRY_SCHEMA}")

    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "census.v2.json").write_text(dump(census))
    (args.out / "telemetry.v1.json").write_text(dump(tele))
    template = (HERE / "viewer.html").read_text()
    html = template.replace("/*CENSUS_JSON*/null", embed(census)).replace("/*TELEMETRY_JSON*/null", embed(tele))
    (args.out / "index.html").write_text(html)
    print(f"{len(checks)} checks matched; wrote {args.out}/index.html "
          f"({len(html):,} B), census.v2.json, telemetry.v1.json")


if __name__ == "__main__":
    main()
