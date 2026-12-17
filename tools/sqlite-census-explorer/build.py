#!/usr/bin/env python3
"""Build the SQLite census explorer's versioned JSON and its single-file HTML viewer.

Every row comes from a public archive or a pinned commit of this repository. The script
re-derives the numbers it can (the per-file census from the public SQLite source archive,
the ELF function rows from #7434's manifest, the all-size function and static block census
that `blocks.py` reproduces from #7438, the Clang 19 source census that `clang.py` reduces
from #7446, the Lean store source sizes from #7424's tree) and
fails if they disagree with the totals the measurements state. Output is deterministic: no
timestamps, sorted keys, sorted rows.

    python3 -I tools/sqlite-census-explorer/build.py \
        --sqlite-src-zip /path/to/sqlite-src-3540100.zip \
        --blocks build/sqlite-census-explorer/blocks.v1.json \\
        --clang build/sqlite-census-explorer/clang.v1.json --out build/sqlite-census-explorer

Writes `census.v2.json`, `telemetry.v2.json` (optional Lean telemetry, separate so it can be
refreshed without touching the census) and `index.html` (both JSON documents embedded).
Without `--blocks` the ELF tab is #7434's < 4096 subset and basic blocks stay pending; without
`--clang` the Clang tabs stay pending.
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
TELEMETRY_SCHEMA = "silmaril.sqlite-census-explorer.lean-telemetry.v2"
BLOCKS_SCHEMA = "silmaril.sqlite-census-explorer.elf-blocks.v1"

# Public upstream archive and its identity (stated in #7433; re-verified by this script).
SRC_ZIP_NAME = "sqlite-src-3540100.zip"
SRC_ZIP_URL = "https://sqlite.org/2026/sqlite-src-3540100.zip"
SRC_ZIP_SHA256 = "387e7f6cad4797b17848c07d453dc6606917bb356a6cfe5a3abafd38c240c71b"
SRC_ZIP_BYTES = 14_899_528
SOURCE_ID = "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"
CHECKIN = "555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"

# Pinned repository commits (heads of the measurement pull requests when this was built).
MAIN = {"pr": None, "branch": "main", "commit": "4dd17ce4370ea3737ba21de0f5e4f588ff0cc751"}
# #7433 merged as 32f14702; #7441 (its excluding-test-db correction) merged as 4dd17ce4.
PR_CENSUS = {"pr": 7433, "branch": "main", "commit": MAIN["commit"], "merged": True, "corrected_by": 7441}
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
    excl = {"< 512 B": (37, 11_019), "512 B – < 4 KiB": (1021, 2_249_605),
            "4 KiB – < 32 KiB": (1018, 11_340_903), "32 KiB – < 128 KiB": (151, 9_135_653),
            "128 KiB – < 1 MiB": (45, 13_822_624), ">= 1 MiB": (5, 10_770_286)}
    for label, want in excl.items():
        got = [r["bytes"] for r in rows if r["bucket"] == label and not r["test_db"]]
        check(f"bucket {label} excluding test/*.db (files, bytes; #7441)", [len(got), sum(got)], list(want), checks)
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
                                 "must equal those #7433 states, as corrected by #7441 (main 4dd17ce4)."},
        "scope": "Fossil-tracked files of the full source tree (not the vendored amalgamation). "
                 "manifest, manifest.tags and manifest.uuid are export metadata, not F records. "
                 "test_db marks the 10 test/*.db files (65,627,648 B): fuzzdata1-8.db, dbfuzz2-seed1.db "
                 "and sessionfuzz-data1.db.",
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
             "commit": "8fa6369acb509d688147a97c1dd79db89ad795de"}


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
    check("row-sum bytes, all rows", sum(r["width"] for r in rows), 914_851, checks)
    scope = (f"Pinned libsqlite3.so ({ELF_BYTES:,} B, SHA-256 {ELF_SHA256}). Every defined, "
             "positive-size STT_FUNC row of .dynsym and .symtab wholly inside one executable "
             "section and one file-backed executable PT_LOAD with agreeing offsets: 1,896 of 2,028 "
             "function entries (126 undefined, 6 zero-size excluded). Rows < 4096 equal #7434's "
             "1,873 rows. 23 rows are > 4096 (22 distinct ranges, max 42,827 B); none is exactly "
             "4096. Row sum 914,851 B (aliases counted per row); 1,617 distinct (offset, length) "
             "ranges total 852,589 B, and their union is also 852,589 B (1,492 intervals).")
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
                                       "row_sum_bytes_all_rows", "row_sum_bytes_gt_4096", "distinct_range_bytes",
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
        "id": "preprocessing", "title": "GCC whole-TU preprocessing (not Clang)",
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


CLANG_SCHEMA = "silmaril.sqlite-census-explorer.clang-decls.v1"
PR_CLANG = {"pr": 7446, "branch": "codex/sqlite-c-functions-hdd",
            "commit": "ab5fe34e3826a84347126105464ba0d708ffdb7f"}


def clang_datasets(clang: dict, checks: list[dict]) -> list[dict]:
    """#7446's Clang 19 physical-source census of the vendored sqlite3.c, as reduced by clang.py."""
    if clang.get("schema") != CLANG_SCHEMA or clang["provenance"]["commit"] != PR_CLANG["commit"]:
        fail("clang JSON is not clang.py output for the pinned #7446 commit")
    if clang["input"]["sha256"] != "0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52":
        fail("clang JSON is not for the vendored amalgamation")
    checks.extend({**c, "check": "#7446 " + c["check"]} for c in clang["checks"])
    cc = clang["compiler"]
    provenance = {**PR_CLANG, "path": clang["provenance"]["path"], "method": clang["provenance"]["method"]
                  + f" ({cc['version']}, package {cc['package']}, image {cc['image']})."}
    source = (f"Vendored amalgamation {clang['input']['path']} ({clang['input']['bytes']:,} B, "
              f"SHA-256 {clang['input']['sha256']}). Offsets are byte offsets in this C source, not ELF "
              "file offsets; these rows are not paired with the ELF tabs.")
    flags = f" Clang flags: {cc['flags']} ({'; '.join(cc['deviations'])})."
    top, nested = clang["classification"]["top_level"], clang["classification"]["nested"]
    by = clang["selected"]["by_class"]
    summary_rows = []
    for name in sorted(set(top) | set(nested)):
        d = by.get(name, {})
        summary_rows.append({"class": name, "top_level": top.get(name, 0), "nested": nested.get(name, 0),
                             "spans_listed": name in by, "sum_bytes": d.get("sum"), "union_bytes": d.get("union"),
                             "p50": d.get("p50"), "p90": d.get("p90"), "p99": d.get("p99"), "max": d.get("max"),
                             "lt_4096": d.get("lt4096"), "eq_4096": d.get("eq4096"),
                             "gt_4096": d["count"] - d["lt4096"] - d["eq4096"] if d else None,
                             "straddles_4096": d.get("straddles4096")})
    functions = by["function_definition"]
    summary = {
        "id": "c_declarations", "title": "Clang 19 source declarations (per class)",
        "status": "measured-open-pr", "provenance": provenance,
        "scope": source + " Counts of active AST nodes with valid physical spans, by class: top-level "
                 "(depth 1) and nested. Byte distributions only for the selected classes (top-level "
                 "function, struct and union definitions). One SQLITE_THREADSAFE=1 configuration; header, "
                 "implicit, macro/mixed and invalid spans excluded." + flags,
        "units": {"*_bytes, p50..max": "source bytes, half-open [begin, end + final token length)",
                  "quantiles": "nearest rank"},
        "summary": {"function_definitions": functions["count"], "functions_lt_4096": functions["lt4096"],
                    "functions_eq_4096": functions["eq4096"],
                    "functions_gt_4096": functions["count"] - functions["lt4096"] - functions["eq4096"],
                    "function_p50": functions["p50"], "function_p90": functions["p90"],
                    "function_p99": functions["p99"], "function_max": functions["max"],
                    "selected_union_bytes": clang["selected"]["all"]["union"],
                    "selected_overlap_bytes": clang["selected"]["overlap_bytes"]},
        "columns": ["class", "top_level", "nested", "spans_listed", "sum_bytes", "union_bytes", "p50", "p90",
                    "p99", "max", "lt_4096", "eq_4096", "gt_4096", "straddles_4096"],
        "rows": summary_rows,
    }
    definitions = {
        "id": "c_definitions", "title": "Clang 19 source definitions (functions, structs, unions)",
        "status": "measured-open-pr", "provenance": provenance,
        "scope": source + " One row per selected top-level definition with a validated physical span. "
                 "Width is the source span, not machine-code size.",
        "units": {"source_offset": "byte offset in sqlite3.c", "width": "source bytes",
                  "sector_4k": "source_offset // 4096", "leaf_32k": "source_offset // 32768"},
        "summary": {"rows": len(clang["rows"]), "function_definitions": functions["count"]},
        "columns": ["class", "name", "kind", "size_bucket", "source_offset", "end_exclusive", "width",
                    "sector_4k", "straddles_4k", "leaf_32k"],
        "rows": clang["rows"],
    }
    nodes = clang["nodes"]
    kinds = clang["classification"]["raw_ast_kinds"]
    check("#7446 AST kind counts sum to nodes seen", sum(kinds.values()), nodes["ast_nodes_seen"], checks)
    ast = {
        "id": "clang_ast", "title": "Clang 19 AST node kinds",
        "status": "measured-open-pr", "provenance": provenance,
        "scope": source + " Counts per Clang AST node kind over the active translation unit "
                 f"({nodes['ast_nodes_seen']:,} nodes, {nodes['all_physical_nodes']:,} with valid physical "
                 f"spans). The AST itself ({clang['ast']['canonical_bytes']:,} B canonicalized, SHA-256 "
                 f"{clang['ast']['canonical_sha256']}) is a scratch artifact and is not shown." + flags,
        "units": {"nodes": "AST nodes of this kind"},
        "summary": {"ast_nodes": nodes["ast_nodes_seen"], "physical_span_nodes": nodes["all_physical_nodes"],
                    "kinds": len(kinds)},
        "exclusions": clang["exclusions"],
        "columns": ["kind", "nodes"],
        "rows": [{"kind": k, "nodes": n} for k, n in sorted(kinds.items())],
    }
    return [summary, definitions, ast]


def pending(id_: str, title: str, needs: str) -> dict:
    return {"id": id_, "title": title, "status": "pending", "provenance": None,
            "scope": needs, "units": {}, "columns": [], "rows": []}


PR_AMALGAMATION = {"pr": 7442, "branch": "codex/sqlite-amalgamation-hdd-bench",
                   "commit": "273a551d632dc394bd6cd090158594908e056943"}
AMALGAMATION_BYTES = 9_582_521
AMALGAMATION_SHA256 = "0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52"
TELEMETRY_COLUMNS = ["run", "input", "phase", "config", "process", "cache", "workers", "lean_threads",
                     "sample", "wall_s", "cpu_user_s", "cpu_sys_s", "peak_rss_kib", "peak_rss_mib",
                     "modules", "leaves", "source_bytes", "olean_bytes", "generated_bytes", "note"]
ELF_INPUT = f"HDD pilot ELF libsqlite3.so ({ELF_BYTES:,} B)"
AMALGAMATION_INPUT = f"vendored amalgamation sqlite3.c ({AMALGAMATION_BYTES:,} B)"


def telemetry_row(**values: object) -> dict:
    return {column: values.get(column) for column in TELEMETRY_COLUMNS}


def elf_store_run() -> tuple[dict, list[dict]]:
    """#7428: Lean HDD stores of the pinned ELF at four leaf sizes."""
    path = "scripts/hdd-bench/sqlite-one-leaf/timings.jsonl"
    lines = git_show(PR_BENCH["commit"], path).decode().splitlines()
    header = json.loads(lines[0])
    if header["elf_sha256"] != ELF_SHA256 or header["elf_bytes"] != ELF_BYTES:
        fail("#7428 timings are not for the pinned ELF")
    rows = []
    for line in lines[1:]:
        r = json.loads(line)
        kind = r["kind"]
        fresh = kind.startswith("import_") or kind.endswith("_proof")
        rows.append(telemetry_row(
            run="elf-store", input=ELF_INPUT, phase=kind, config=r.get("config"),
            process="fresh process" if fresh else "build process" if "build" in kind else "generator process",
            cache="warm (OS cache)" if r.get("cache") == "os_warm" or fresh else "not controlled",
            workers=r.get("pool") if isinstance(r.get("pool"), int) else r.get("parallel_pool") or 1,
            lean_threads=r.get("lean_j"), sample=r.get("sample"),
            wall_s=r.get("wall_s", r.get("wall_s_mean")),
            peak_rss_mib=r.get("per_proc_peak_rss_mib", r.get("peak_rss_outer_mib")),
            modules=r.get("modules"), leaves=r.get("leaves"), source_bytes=r.get("source_bytes_total"),
            olean_bytes=r.get("olean_bytes_total"),
            note=r.get("note") or (f"branch level {r['branch_level']}, wall is the per-module mean"
                                   if kind == "branch_build" else None)))
    run = {
        "id": "elf-store", "status": "measured-open-pr", "provenance": {**PR_BENCH, "path": path},
        "input": {"kind": "ELF", "label": ELF_INPUT, "bytes": ELF_BYTES, "sha256": ELF_SHA256},
        "geometry": {"page_size": 4096, "leaf_bytes": [32768, 131072, 262144, 2097152],
                     "fanout": 4, "layout": "hierarchical"},
        "toolchain": header["toolchain"], "lean_commit": header["lean_commit"],
        "generator_commit": header["generator_commit"],
        "notes": [header["lean_j_flag_note"], header["rss_note"], header["shared_deps_note"],
                  "Imports and proofs are fresh processes over pre-built .olean files with a warm OS "
                  "cache; build-phase cache state was not controlled."],
    }
    return run, rows


def amalgamation_run(checks: list[dict]) -> tuple[dict, list[dict]]:
    """#7442: a Lean HDD store of the exact vendored amalgamation bytes (not the ELF)."""
    path = "docs/projects/hdd-sqlite-amalgamation.md"
    doc = git_show(PR_AMALGAMATION["commit"], path).decode()
    src = git_show(MAIN["commit"], "corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c")
    check("#7442 input bytes (vendored sqlite3.c)", len(src), AMALGAMATION_BYTES, checks)
    check("#7442 input SHA-256", hashlib.sha256(src).hexdigest(), AMALGAMATION_SHA256, checks)
    if f"{AMALGAMATION_BYTES:,} bytes" not in doc or AMALGAMATION_SHA256 not in doc:
        fail("#7442 document does not name the vendored amalgamation")
    num = lambda text: float(text.replace(",", "").split()[0])
    phases = {}
    for m in re.finditer(r"^\| (Generate|Exact verify|Clean generated compile|Fresh root import|"
                         r"Fresh one-leaf import) \| ([\d.]+) s \| ([\d.]+) s \| ([\d.]+) s \| "
                         r"([\d,]+) KiB \|$", doc, re.M):
        phases[m[1]] = (num(m[2]), num(m[3]), num(m[4]), int(num(m[5])))
    want = {"Generate": (34.1646, 33.48, 0.18, 38_880), "Exact verify": (34.7129, 33.96, 0.24, 38_880),
            "Clean generated compile": (76.9454, 246.43, 40.99, 687_224),
            "Fresh root import": (0.2686, 0.16, 0.07, 662_656),
            "Fresh one-leaf import": (0.2176, 0.14, 0.05, 662_656)}
    check("#7442 phase table (wall, user, sys, RSS KiB)", phases, want, checks)
    samples = [float(x) for x in re.findall(r"([\d.]+) ms", doc.split("Three wall samples were", 1)[1].split(".\n", 1)[0])]
    check("#7442 warm cat samples (ms)", samples, [3.245, 3.002, 2.725], checks)
    topology = {"leaves": 293, "branches_by_level": [74, 19, 5, 2], "roots": 1, "lean_sources": 394,
                "lean_source_bytes": 21_862_324, "generated_bytes": 23_487_118, "olean_bytes": 20_915_424}
    for text in ("293 leaf modules", "74, 19, 5, and 2", "394 Lean source files totaling 21,862,324 bytes",
                 "All generated files total 23,487,118 bytes", "20,915,424 bytes of `.olean` files",
                 "four-worker pool, and one Lean thread per worker", "4 KiB pages, 32 KiB leaves",
                 "fanout 4", "All 394 modules passed"):
        if text not in doc:
            fail(f"#7442 document no longer states {text!r}")
    check("#7442 module count = leaves + branches + root", 293 + 74 + 19 + 5 + 2 + 1, 394, checks)
    base = dict(run="amalgamation-store", input=AMALGAMATION_INPUT, config="32kib")
    rows = [telemetry_row(**base, phase="os_read_cat", process="fresh child process",
                          cache="warm (default FS cache)", workers=1, sample=k + 1, wall_s=ms / 1000,
                          note="cat sqlite3.c > /dev/null; child CPU 0.00 s user, 0.00-0.01 s sys")
            for k, ms in enumerate(samples)]
    meta = {"Generate": ("generate", "generator process", 1, None, dict(modules=394, leaves=293,
                         source_bytes=21_862_324, generated_bytes=23_487_118)),
            "Exact verify": ("exact_verify", "generator process", 1, None,
                             dict(note="regenerated bytes compared exactly")),
            "Clean generated compile": ("clean_compile", "worker pool (4 Lean processes)", 4, 1,
                                        dict(modules=394, olean_bytes=20_915_424,
                                             note="CPU is child rusage summed over workers; RSS is the largest worker VmHWM")),
            "Fresh root import": ("import_root", "fresh process", 1, None,
                                  dict(note="checks Generated.LeanHdd.Sqlite35401.file")),
            "Fresh one-leaf import": ("import_leaf", "fresh process", 1, None,
                                      dict(note="checks Leaf_00000000.tree"))}
    for name, (wall, user, sys_, rss) in phases.items():
        phase, process, workers, threads, extra = meta[name]
        rows.append(telemetry_row(**base, phase=phase, process=process, cache="warm (default FS cache)",
                                  workers=workers, lean_threads=threads, sample=1, wall_s=wall,
                                  cpu_user_s=user, cpu_sys_s=sys_, peak_rss_kib=rss, **extra))
    run = {
        "id": "amalgamation-store", "status": "measured-open-pr",
        "provenance": {**PR_AMALGAMATION, "path": path,
                       "driver": "scripts/hdd-bench/sqlite-amalgamation/bench.py"},
        "input": {"kind": "C source (vendored amalgamation, exact bytes; not the ELF)",
                  "label": AMALGAMATION_INPUT, "path": "corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c",
                  "bytes": AMALGAMATION_BYTES, "sha256": AMALGAMATION_SHA256},
        "geometry": {"page_size": 4096, "leaf_bytes": 32768, "fanout": 4, "layout": "hierarchical"},
        "topology": topology,
        "notes": ["Warm default filesystem cache throughout; no cold-cache or direct-I/O measurement.",
                  "Imports are fresh Lean processes over already built .olean files.",
                  "Shared dependency Silmaril.Machine.HDD.Thms was prebuilt outside the timings.",
                  "Generation, compile and import timings only; they are not proof throughput and "
                  "are not extrapolated to it."],
    }
    return run, rows


def telemetry(checks: list[dict]) -> dict:
    runs, rows = [], []
    for run, run_rows in (elf_store_run(), amalgamation_run(checks)):
        runs.append(run)
        rows.extend(run_rows)
    return {
        "schema": TELEMETRY_SCHEMA, "census_schema": SCHEMA, "status": "measured-open-pr",
        "scope": "Optional Lean HDD generate/verify/build/import timings, by run. Each run names its "
                 "input: the pinned ELF (#7428) or the exact vendored amalgamation source (#7442). "
                 "Not proof throughput; nothing is extrapolated. The census does not depend on this document.",
        "units": {"wall_s": "seconds", "cpu_user_s": "seconds", "cpu_sys_s": "seconds",
                  "peak_rss_kib": "KiB (#7442)", "peak_rss_mib": "MiB (#7428)",
                  "source_bytes": "generated .lean bytes", "olean_bytes": ".olean bytes",
                  "generated_bytes": "all generated files"},
        "columns": TELEMETRY_COLUMNS,
        "checks": checks,
        "runs": runs,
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
    parser.add_argument("--clang", type=Path, help="clang.py output (#7446); without it the Clang tabs stay pending")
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
        *(clang_datasets(json.loads(args.clang.read_text()), checks) if args.clang else [
            pending("c_declarations", "Clang 19 source declarations (per class)",
                    "Pending in this build: run clang.py over #7446's receipt and pass --clang."),
            pending("clang_ast", "Clang 19 AST node kinds", "Pending in this build: pass --clang.")]),
        pending("clang_preprocessing", "Clang preprocessed output",
                "Pending: no durable Clang preprocessed (-E) output paired with the #7446 AST run exists. "
                "The GCC whole-TU preprocessing tab is a different compiler and is not this."),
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
    tele = json.loads(args.telemetry.read_text()) if args.telemetry else telemetry([])
    if tele.get("schema") != TELEMETRY_SCHEMA:
        fail(f"telemetry schema must be {TELEMETRY_SCHEMA}")

    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "census.v2.json").write_text(dump(census))
    (args.out / "telemetry.v2.json").write_text(dump(tele))
    template = (HERE / "viewer.html").read_text()
    html = template.replace("/*CENSUS_JSON*/null", embed(census)).replace("/*TELEMETRY_JSON*/null", embed(tele))
    (args.out / "index.html").write_text(html)
    print(f"{len(checks)} checks matched; wrote {args.out}/index.html "
          f"({len(html):,} B), census.v2.json, telemetry.v2.json")


if __name__ == "__main__":
    main()
