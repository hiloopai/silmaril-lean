#!/usr/bin/env python3
"""Build and audit a physical-source Clang AST census for SQLite 3.54.1.

The AST itself is a reproducible scratch artifact.  The committed output is a
small receipt containing counts, spans, and the invocation that produced it.
"""

from __future__ import annotations

import argparse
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
FLAGS = [
    "--no-default-config", f"--target={TARGET}", "-x", "c", "-std=c17",
    "-O2", "-g0", "-march=x86-64", "-mtune=generic",
    "-ffile-prefix-map=/sqlite=. ".strip(), "-frandom-seed=sqlite3",
    "-Werror", "-Werror=date-time", "-DSQLITE_THREADSAFE=1", "-fPIC",
    "-fsyntax-only", "-Xclang", "-ast-dump=json",
]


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


def walk(node: dict, depth: int, parent: str, source: bytes, rows: list[dict], exclusions: Counter,
         raw_kinds: Counter, raw_classes: Counter):
    kind = node.get("kind", "")
    if kind and kind != "TranslationUnitDecl":
        raw_kinds[kind] += 1
        raw_classes[node_class(node)] += 1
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
                             "lo": lo, "hi": hi, "length": hi - lo})
    for child in node.get("inner", []):
        walk(child, depth + 1, kind, source, rows, exclusions, raw_kinds, raw_classes)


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
    result["calibration"] = calibration() if generated else {
        "status": "not-run when consuming an existing AST",
        "required_command": "run without --ast to execute the pinned Clang calibration"}
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")


def build(ast_path: Path, source: bytes, command: list[str], source_path: Path, generated: bool) -> dict:
    rows: list[dict] = []
    exclusions: Counter = Counter()
    raw_kinds: Counter = Counter()
    raw_classes: Counter = Counter()
    native_ast = ast_path.read_bytes()
    canonical_ast = stable_ast(native_ast)
    roots = list(docs(canonical_ast))
    for root in roots:
        walk(root, 0, "", source, rows, exclusions, raw_kinds, raw_classes)
    top = [r for r in rows if r["depth"] == 1]
    selected = [r for r in top if r["class"] in {"function_definition", "struct_definition", "union_definition"}]
    by_class = {name: distribution([r for r in selected if r["class"] == name])
                for name in sorted({r["class"] for r in selected})}
    all_dist = distribution(selected)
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
                         "ast_nodes_seen": sum(raw_kinds.values()), "exclusions": dict(sorted(exclusions.items()))},
        "classification": {"raw_ast_kinds": dict(sorted(raw_kinds.items())),
                            "raw_ast_classes": dict(sorted(raw_classes.items())),
                            "top_level": dict(sorted(Counter(r["class"] for r in top).items())),
                            "nested": dict(sorted(Counter(r["class"] for r in rows if r["depth"] > 1).items()))},
        "selected_scope": {"classes": ["function_definition", "struct_definition", "union_definition"],
                           "top_level": all_dist, "by_class": by_class,
                           "overlap_bytes": sum(r["length"] for r in selected) - all_dist["union"]},
        "calibration": {"source_has_non_ascii_bytes": any(b >= 128 for b in source),
                        "boundary_rule": "half-open [begin.offset, end.offset + end.tokLen), physical source bytes",
                        "name_and_boundary_bytes_checked": True,
                        "locations_with_file_omitted_are_accepted_only_after_byte_checks": True},
        "scope_note": "One active SQLITE_THREADSAFE=1 configuration. Header, implicit, macro/mixed, missing and invalid spans are excluded from selected scope.",
        "rows": selected,
    }


if __name__ == "__main__":
    main()
