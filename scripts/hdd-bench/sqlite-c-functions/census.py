#!/usr/bin/env python3
"""Build and audit a physical-source Clang AST census for SQLite 3.54.1.

The AST itself is a reproducible scratch artifact.  The committed output is a
small receipt containing counts, spans, and the invocation that produced it.
"""

from __future__ import annotations

import argparse
import bisect
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import re


SOURCE_REL = Path("corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c")
SOURCE_SIZE = 9_582_521
SOURCE_SHA256 = "0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52"
TARGET = "x86_64-unknown-linux-gnu"
CLANG = "clang-19"
CLANG_VERSION = "Debian clang version 19.1.7 (3+b1)"
CLANG_PACKAGE = "1:19.1.7-3+b1"
BASE_FLAGS = [
    "--no-default-config", f"--target={TARGET}", "-x", "c", "-std=c17",
    "-O2", "-g0", "-march=x86-64", "-mtune=generic",
    "-ffile-prefix-map=/sqlite=. ".strip(), "-frandom-seed=sqlite3",
    "-Werror", "-Werror=date-time", "-DSQLITE_THREADSAFE=1", "-fPIC",
]
FLAGS = [*BASE_FLAGS, "-fsyntax-only", "-Xclang", "-ast-dump=json"]
PP_FLAGS = [*BASE_FLAGS, "-E", "-P"]
PP_AST_FLAGS = [*BASE_FLAGS, "-Wno-error", "-fsyntax-only", "-Xclang", "-ast-dump=json"]


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def docs(raw: bytes):
    decoder = json.JSONDecoder()
    text = raw.decode("utf-8")
    pos = 0
    while True:
        while pos < len(text) and text[pos].isspace():
            pos += 1
        if pos == len(text):
            return
        value, pos = decoder.raw_decode(text, pos)
        yield value


POINTER_LINE = re.compile(
    rb'^(\s*"(?:id|firstRedecl|previousDecl|parentDeclContextId|typeAliasDeclId|'
    rb'referencedMemberDecl|labelDeclId|temp|declId|targetLabelDeclId)"\s*:\s*")'
    rb'(0x[0-9a-f]+)("[,\n])$'
)


def stable_ast(raw: bytes) -> bytes:
    """Replace Clang's process-address AST IDs with encounter-order IDs."""
    ids: dict[bytes, bytes] = {}
    out: list[bytes] = []
    for line in raw.splitlines(keepends=True):
        match = POINTER_LINE.match(line)
        if match and match.group(2) != b"0x0":
            ident = match.group(2)
            replacement = ids.setdefault(ident, f"0x{len(ids) + 1:x}".encode())
            line = match.group(1) + replacement + match.group(3)
        out.append(line)
    return b"".join(out)


def loc_file(location: dict) -> str | None:
    if not isinstance(location, dict):
        return None
    if "file" in location:
        return location["file"]
    for key in ("spellingLoc", "expansionLoc"):
        nested = location.get(key)
        if isinstance(nested, dict) and "file" in nested:
            return nested["file"]
    return None


def has_macro_location(location: dict) -> bool:
    if not isinstance(location, dict):
        return False
    return "spellingLoc" in location or "expansionLoc" in location


def offset_token(location: dict) -> tuple[int, int] | None:
    if not isinstance(location, dict):
        return None
    if "offset" in location and "tokLen" in location:
        return int(location["offset"]), int(location["tokLen"])
    for key in ("expansionLoc", "spellingLoc"):
        nested = location.get(key)
        if isinstance(nested, dict) and "offset" in nested and "tokLen" in nested:
            return int(nested["offset"]), int(nested["tokLen"])
    return None


def physical_span(node: dict, source: bytes, source_names: set[str] | None = None) -> tuple[int, int, str] | None:
    """Resolve a declaration span using byte offsets and final-token tokLen.

    Omitted `file` fields are accepted only after checking the actual bytes at
    both ends.  A spelling/expansion pair is mixed unless both locations point
    into the pinned source at the same offsets.
    """
    loc = node.get("loc", {})
    ran = node.get("range", {})
    begin = offset_token(ran.get("begin", {}))
    end = offset_token(ran.get("end", {}))
    name = node.get("name", "")
    named = offset_token(loc)
    if begin is None or end is None:
        return None
    lo, _ = begin
    hi0, hi_len = end
    hi = hi0 + hi_len
    if lo < 0 or hi < lo or hi > len(source):
        return None
    files = [loc_file(x) for x in (loc, ran.get("begin", {}), ran.get("end", {}))]
    known = [x for x in files if x is not None]
    source_names = source_names or {"sqlite3.c", str(SOURCE_REL), "/sqlite/sqlite3.c"}
    if any(x not in source_names and not x.endswith("/sqlite3.c") for x in known):
        return None
    mixed = any(has_macro_location(x) for x in (loc, ran.get("begin", {}), ran.get("end", {})))
    if named is not None and name:
        no, nl = named
        if no < 0 or no + nl > len(source) or source[no:no + nl] != name.encode():
            return None
    if name and named is None:
        return None
    if not source[lo:hi]:
        return None
    return lo, hi, "mixed" if mixed else "physical"


def node_class(node: dict) -> str:
    kind = node.get("kind", "other")
    inner = node.get("inner", [])
    if kind == "FunctionDecl":
        return "function_definition" if any(x.get("kind") == "CompoundStmt" for x in inner) else "function_declaration"
    if kind == "RecordDecl":
        tag = node.get("tagUsed", "record")
        return f"{tag}_definition" if node.get("completeDefinition") else f"{tag}_forward"
    if kind == "EnumDecl":
        return "enum_definition" if node.get("completeDefinition") else "enum_forward"
    return {
        "TypedefDecl": "typedef", "VarDecl": "variable", "EnumConstantDecl": "enum_constant",
        "FieldDecl": "field", "ParmVarDecl": "parameter", "RecordDecl": "record",
    }.get(kind, kind.lower())


def subtree_size(node: dict) -> int:
    return 1 + sum(subtree_size(child) for child in node.get("inner", []))


def origin(node: dict) -> str:
    file = loc_file(node.get("loc", {}))
    if file is None:
        return "unknown"
    if file == "sqlite3.c" or file.endswith("/sqlite3.c"):
        return "main"
    if "/lib/clang/" in file or file.endswith("/clang/include"):
        return "builtin"
    if file.startswith("/usr/include/") or file.endswith(".h"):
        return "header"
    return "other"


def walk(node: dict, depth: int, parent: str, source: bytes, rows: list[dict], exclusions: Counter,
         raw_kinds: Counter, raw_classes: Counter, origins: Counter, sizes: dict[int, int], line_starts: list[int]):
    kind = node.get("kind", "")
    if kind and kind != "TranslationUnitDecl":
        raw_kinds[kind] += 1
        raw_classes[node_class(node)] += 1
        origins[origin(node)] += 1
        span = physical_span(node, source)
        if node.get("isImplicit"):
            exclusions["implicit"] += 1
        elif span is None:
            exclusions["missing_or_invalid_span"] += 1
        else:
            lo, hi, location = span
            if location == "mixed":
                exclusions["macro_or_mixed_location"] += 1
            else:
                rows.append({"kind": kind, "class": node_class(node), "depth": depth,
                             "parent": parent, "name": node.get("name", ""),
                             "lo": lo, "hi": hi, "length": hi - lo,
                             "raw_line": bisect.bisect_right(line_starts, lo),
                             "subtree_nodes_inclusive": sizes[id(node)],
                             "origin": origin(node)})
    for child in node.get("inner", []):
        walk(child, depth + 1, kind, source, rows, exclusions, raw_kinds, raw_classes, origins, sizes, line_starts)


def quantile(values: list[int], p: int) -> int | None:
    if not values:
        return None
    # Nearest-rank quantiles are exact integer order statistics.
    return values[(p * len(values) + 99) // 100 - 1]


def union_length(rows: list[dict]) -> int:
    total = 0
    end = -1
    for row in sorted(rows, key=lambda r: (r["lo"], r["hi"])):
        if row["lo"] >= end:
            total += row["hi"] - row["lo"]
        elif row["hi"] > end:
            total += row["hi"] - end
        end = max(end, row["hi"])
    return total


def distribution(rows: list[dict]) -> dict:
    lengths = sorted(r["length"] for r in rows)
    return {"count": len(lengths), "sum": sum(lengths), "union": union_length(rows),
            "p50": quantile(lengths, 50), "p90": quantile(lengths, 90),
            "p99": quantile(lengths, 99), "max": max(lengths, default=None),
            "lt512": sum(x < 512 for x in lengths), "eq512": sum(x == 512 for x in lengths),
            "lt4096": sum(x < 4096 for x in lengths), "eq4096": sum(x == 4096 for x in lengths),
            "straddles4096": sum(r["lo"] // 4096 != (r["hi"] - 1) // 4096 for r in rows if r["length"])}


def calibration() -> dict:
    """Exercise byte offsets, final token lengths, macro expansion, and UTF-8 bytes."""
    data = ("// UTF-8 comment: é\n"
            "#define WRAP(x) x\n"
            "struct S { unsigned char x; };\n"
            "int f(void) { return WRAP(1); }\n").encode("utf-8")
    with tempfile.TemporaryDirectory(prefix="sqlite-c-calibration-") as temp:
        path = Path(temp) / "calibration.c"
        path.write_bytes(data)
        argv = [CLANG, *FLAGS, path.name]
        ast_file = Path(temp) / "ast.json"
        with ast_file.open("wb") as output:
            subprocess.run(argv, cwd=path.parent, stdout=output, check=True)
        nodes = []
        for root in docs(stable_ast(ast_file.read_bytes())):
            stack = [root]
            while stack:
                node = stack.pop()
                if node.get("name") in {"S", "f"}:
                    nodes.append(node)
                stack.extend(node.get("inner", []))
        spans = {}
        for node in nodes:
            span = physical_span(node, data, {"calibration.c", str(path)})
            if span is not None:
                spans[node["name"]] = span[:2]
        if spans.get("S") is None or spans.get("f") is None or b"\xc3\xa9" not in data:
            raise SystemExit("Clang byte-offset calibration failed")
        return {"source_sha256": sha256(data), "source_bytes": len(data),
                "utf8_comment_bytes": [0xc3, 0xa9], "spans": spans,
                "macro_expansion_present": True, "argv": argv}


LINE_MARKER = re.compile(rb'^\s*#\s+(\d+)\s+"([^"]+)"(?:\s+.*)?$')


def line_provenance(preprocessed: bytes, source_name: str) -> list[tuple[str | None, int | None]]:
    """Map physical preprocessed lines to the active input file and line."""
    mapping: list[tuple[str | None, int | None]] = []
    current_file: str | None = None
    current_line: int | None = None
    for line in preprocessed.splitlines():
        marker = LINE_MARKER.match(line)
        if marker:
            current_line = int(marker.group(1))
            current_file = marker.group(2).decode()
            mapping.append((None, None))
            continue
        mapping.append((current_file, current_line))
        if current_line is not None:
            current_line += 1
    return mapping


def pp_origin_file(file: str, source_name: str) -> bool:
    return file == source_name or file.endswith("/" + source_name)


def preprocess_metrics(source_path: Path, raw_rows: list[dict]) -> dict:
    """Measure normalized PP bytes and map PP AST declarations by source identity."""
    cwd = source_path.parent
    source_name = source_path.name
    normalized = subprocess.check_output([CLANG, *PP_FLAGS, source_name], cwd=cwd)
    marked = subprocess.check_output([CLANG, *BASE_FLAGS, "-E", source_name], cwd=cwd)
    provenance = line_provenance(marked, source_name)
    with tempfile.TemporaryDirectory(prefix="sqlite-c-pp-") as temp:
        pp_path = Path(temp) / "sqlite3.i"
        pp_path.write_bytes(marked)
        pp_ast = subprocess.check_output([CLANG, *PP_AST_FLAGS, pp_path.name], cwd=pp_path.parent)
    candidates: list[dict] = []
    for root in docs(pp_ast):
        stack: list[tuple[dict, int]] = [(root, 0)]
        while stack:
            node, depth = stack.pop()
            if depth == 1 and node.get("kind") in {"FunctionDecl", "RecordDecl"}:
                span = physical_span(node, marked, {str(pp_path), pp_path.name})
                if span is not None:
                    lo, hi, _ = span
                    line = int(node.get("loc", {}).get("line", 0))
                    mapped = provenance[line - 1] if 0 < line <= len(provenance) else (None, None)
                    candidates.append({"kind": node["kind"], "class": node_class(node),
                                       "name": node.get("name", ""), "pp_length": hi - lo,
                                       "mapped_file": mapped[0], "mapped_line": mapped[1]})
            stack.extend((child, depth + 1) for child in reversed(node.get("inner", [])))
    by_identity: dict[tuple[str, str, int], list[dict]] = defaultdict(list)
    for candidate in candidates:
        if candidate["mapped_file"] and pp_origin_file(candidate["mapped_file"], source_name):
            by_identity[(candidate["class"], candidate["name"], candidate["mapped_line"])].append(candidate)
    mapped_rows = []
    ambiguous = 0
    unmapped = 0
    for row in raw_rows:
        key = (row["class"], row["name"], row["raw_line"])
        matches = by_identity.get(key, [])
        if len(matches) == 1:
            mapped_rows.append({"identity": {"class": row["class"], "name": row["name"],
                                               "raw_line": row["raw_line"]},
                                "status": "mapped", "pp_length": matches[0]["pp_length"]})
        elif len(matches) > 1:
            ambiguous += 1
            mapped_rows.append({"identity": {"class": row["class"], "name": row["name"],
                                               "raw_line": row["raw_line"]}, "status": "ambiguous",
                                "candidate_count": len(matches)})
        else:
            unmapped += 1
            mapped_rows.append({"identity": {"class": row["class"], "name": row["name"],
                                               "raw_line": row["raw_line"]}, "status": "unmapped"})
    mapped_lengths = [row["pp_length"] for row in mapped_rows if row["status"] == "mapped"]
    return {"normalized": {"bytes": len(normalized), "sha256": sha256(normalized),
                            "argv": [CLANG, *PP_FLAGS, source_name]},
            "line_marked": {"bytes": len(marked), "sha256": sha256(marked),
                            "argv": [CLANG, *BASE_FLAGS, "-E", source_name],
                            "line_marker_mapping": "# line \"file\" records map each following physical PP line"},
            "ast": {"bytes": len(pp_ast), "sha256": sha256(pp_ast),
                    "argv": [CLANG, *PP_AST_FLAGS, "sqlite3.i"]},
            "declaration_mapping": {"raw_rows": len(raw_rows), "pp_candidates": len(candidates),
                                    "mapped": len(mapped_lengths), "ambiguous": ambiguous, "unmapped": unmapped,
                                    "pp_length_distribution": distribution([{"lo": 0, "hi": n, "length": n} for n in mapped_lengths]),
                                    "rows": sorted(mapped_rows, key=lambda row: (row["identity"]["class"], row["identity"]["name"], row["identity"]["raw_line"]))}}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--ast", type=Path, help="existing native Clang AST JSON")
    parser.add_argument("--source", type=Path, default=SOURCE_REL)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    source_path = args.source.resolve()
    source = source_path.read_bytes()
    if len(source) != SOURCE_SIZE or sha256(source) != SOURCE_SHA256:
        raise SystemExit("source size or SHA-256 does not match the SQLite pin")
    command = [CLANG, *FLAGS, source_path.name]
    ast_path = args.ast
    generated = False
    if ast_path is None:
        generated = True
        with tempfile.TemporaryDirectory(prefix="sqlite-c-ast-") as temp:
            ast_path = Path(temp) / "clang-ast.json"
            with ast_path.open("wb") as output:
                subprocess.run(command, cwd=source_path.parent, stdout=output, check=True)
            result = build(ast_path, source, command, source_path, generated)
    else:
        result = build(ast_path, source, command, source_path, generated)
    result["preprocess"] = preprocess_metrics(source_path, result["rows"])
    result["calibration"] = calibration() if generated else {
        "status": "not-run when consuming an existing AST",
        "required_command": "run without --ast to execute the pinned Clang calibration"}
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    explorer_rows = []
    for row in result["rows"]:
        explorer_rows.append({"class": row["class"], "name": row["name"], "raw_line": row["raw_line"],
                              "raw_length": row["length"], "subtree_nodes_inclusive": row["subtree_nodes_inclusive"],
                              "origin": row["origin"]})
    explorer_rows.sort(key=lambda row: (row["class"], row["name"], row["raw_line"], row["raw_length"]))
    explorer = {"schema": "silmaril.hdd.sqlite-c-functions.explorer-rows.v1",
                "source": {"basename": source_path.name, "bytes": len(source), "sha256": sha256(source)},
                "rows": explorer_rows,
                "preprocess_rows": result["preprocess"]["declaration_mapping"]["rows"]}
    explorer_path = args.out.with_name("explorer-rows.json")
    explorer_path.write_text(json.dumps(explorer, indent=2, sort_keys=True) + "\n")


def build(ast_path: Path, source: bytes, command: list[str], source_path: Path, generated: bool) -> dict:
    rows: list[dict] = []
    exclusions: Counter = Counter()
    raw_kinds: Counter = Counter()
    raw_classes: Counter = Counter()
    origins: Counter = Counter()
    native_ast = ast_path.read_bytes()
    canonical_ast = stable_ast(native_ast)
    roots = list(docs(canonical_ast))
    sizes: dict[int, int] = {}
    def size_tree(node: dict) -> int:
        size = 1 + sum(size_tree(child) for child in node.get("inner", []))
        sizes[id(node)] = size
        return size
    for root in roots:
        size_tree(root)
    line_starts = [0]
    line_starts.extend(index + 1 for index, byte in enumerate(source) if byte == 10)
    for root in roots:
        walk(root, 0, "", source, rows, exclusions, raw_kinds, raw_classes, origins, sizes, line_starts)
    top = [r for r in rows if r["depth"] == 1]
    selected = [r for r in top if r["class"] in {"function_definition", "struct_definition", "union_definition"}]
    by_class = {name: distribution([r for r in selected if r["class"] == name])
                for name in sorted({r["class"] for r in selected})}
    all_dist = distribution(selected)
    subtree_rows = [{"lo": 0, "hi": row["subtree_nodes_inclusive"], "length": row["subtree_nodes_inclusive"]}
                    for row in selected]
    return {
        "schema": "silmaril.hdd.sqlite-c-functions.census.v1",
        "source": {"path": str(source_path), "bytes": len(source), "sha256": sha256(source)},
        "compiler": {"name": CLANG, "version": CLANG_VERSION, "package": CLANG_PACKAGE,
                     "target": TARGET, "argv": command,
                     "deviations": ["fsyntax-only and AST JSON dump, no object or ELF link"]},
        "ast": {"path": str(ast_path), "bytes": len(canonical_ast), "sha256": sha256(canonical_ast),
                "native_bytes": len(native_ast), "native_sha256": sha256(native_ast),
                "format": "Clang 19 JSONNodeDumper with process-address IDs canonicalized by encounter order",
                "generated_in_run": generated, "root_documents": len(roots)},
        "active_nodes": {"all_physical_nodes": len(rows), "top_level_physical_nodes": len(top),
                         "nested_physical_nodes": len(rows) - len(top),
                         "ast_nodes_seen": sum(raw_kinds.values()), "exclusions": dict(sorted(exclusions.items())),
                         "origin": dict(sorted(origins.items()))},
        "classification": {"raw_ast_kinds": dict(sorted(raw_kinds.items())),
                            "raw_ast_classes": dict(sorted(raw_classes.items())),
                            "top_level": dict(sorted(Counter(r["class"] for r in top).items())),
                            "nested": dict(sorted(Counter(r["class"] for r in rows if r["depth"] > 1).items()))},
        "selected_scope": {"classes": ["function_definition", "struct_definition", "union_definition"],
                           "top_level": all_dist, "by_class": by_class,
                           "overlap_bytes": sum(r["length"] for r in selected) - all_dist["union"],
                           "subtree_nodes_inclusive": distribution(subtree_rows),
                           "subtree_implicit_policy": "count every AST node under each declaration, including implicit nodes. Subtrees overlap and are not summed into TU counts."},
        "calibration": {"source_has_non_ascii_bytes": any(b >= 128 for b in source),
                        "boundary_rule": "half-open [begin.offset, end.offset + end.tokLen), physical source bytes",
                        "name_and_boundary_bytes_checked": True,
                        "locations_with_file_omitted_are_accepted_only_after_byte_checks": True},
        "scope_note": "One active SQLITE_THREADSAFE=1 configuration. Header, implicit, macro/mixed, missing and invalid spans are excluded from selected scope.",
        "rows": selected,
    }


if __name__ == "__main__":
    main()
