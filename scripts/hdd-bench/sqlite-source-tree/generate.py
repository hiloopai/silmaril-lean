#!/usr/bin/env python3
"""Census, verify, and stream a Lean HDD view of a Fossil SQLite tree.

The Fossil manifest is authoritative.  ``manifest`` and its two companion files
are archive metadata and are never silently added to the tracked set.  ``census``
and ``verify`` stream file contents.  ``generate`` emits one named ``File`` value
per selected tracked path and one deterministic ``Root`` value.  ``--dry-run``
performs the complete census and reports generation counts without writing Lean.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import tempfile
from typing import Iterable


FOSSIL_ID = "555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"
ARCHIVE_SHA256 = "387e7f6cad4797b17848c07d453dc6606917bb356a6cfe5a3abafd38c240c71b"
SCHEMA = "silmaril.sqlite-source-tree"
SCHEMA_VERSION = 1
NAME = re.compile(r"[^A-Za-z0-9_]")


def fossil_unescape(value: str) -> str:
    out: list[str] = []
    index = 0
    while index < len(value):
        if value[index] == "\\" and index + 1 < len(value):
            code = value[index + 1]
            if code == "s":
                out.append(" ")
                index += 2
                continue
            if code == "n":
                out.append("\n")
                index += 2
                continue
            if code == "\\":
                out.append("\\")
                index += 2
                continue
        out.append(value[index])
        index += 1
    return "".join(out)


def parse_manifest(root: Path) -> list[dict[str, str]]:
    rows: list[dict[str, str]] = []
    for line in (root / "manifest").read_text(encoding="utf-8").splitlines():
        if not line.startswith("F "):
            continue
        fields = line[2:].split(" ")
        path, digest = fossil_unescape(fields[0]), fields[1]
        permission = fields[2] if len(fields) > 2 else ""
        rows.append({"path": path, "digest": digest, "algorithm": "sha1" if len(digest) == 40 else "sha3-256",
                     "permission": permission})
    rows.sort(key=lambda row: row["path"].encode("utf-8"))
    if len({row["path"] for row in rows}) != len(rows):
        raise ValueError("Fossil manifest contains duplicate paths")
    return rows


def hash_file(path: Path, algorithm: str) -> tuple[int, str]:
    digest = hashlib.sha1() if algorithm == "sha1" else hashlib.sha3_256()
    size = 0
    with path.open("rb") as stream:
        while chunk := stream.read(1024 * 1024):
            size += len(chunk)
            digest.update(chunk)
    return size, digest.hexdigest()


def census(root: Path, rows: list[dict[str, str]], verify: bool) -> dict:
    missing = 0
    mismatched = 0
    total = 0
    buckets = {"lt512": [0, 0], "lt4096": [0, 0], "lt32768": [0, 0],
               "lt131072": [0, 0], "lt1048576": [0, 0], "ge1048576": [0, 0]}
    counts = {"regular": 0, "executable": 0, "symlink": 0}
    for row in rows:
        path = root / row["path"]
        if not path.is_file() or path.is_symlink():
            missing += 1
            continue
        size, digest = hash_file(path, row["algorithm"])
        row["bytes"] = size
        total += size
        if row["permission"] == "x":
            counts["executable"] += 1
        elif row["permission"] == "l":
            counts["symlink"] += 1
        else:
            counts["regular"] += 1
        bound = next((name for name, limit in (("lt512", 512), ("lt4096", 4096), ("lt32768", 32768),
                                               ("lt131072", 131072), ("lt1048576", 1048576)) if size < limit), "ge1048576")
        buckets[bound][0] += 1
        buckets[bound][1] += size
        if verify and digest != row["digest"]:
            mismatched += 1
    return {"tracked_file_count": len(rows), "tracked_bytes": total, "permissions": counts,
            "buckets": buckets, "missing": missing, "mismatched": mismatched,
            "verified": verify, "verification_ok": missing == 0 and mismatched == 0}


def ident(path: str) -> str:
    value = NAME.sub("_", path.replace("/", "_"))
    if not value or value[0].isdigit():
        value = "file_" + value
    return "file_" + value.lower()


def lean_string(value: str) -> str:
    return json.dumps(value, ensure_ascii=False)


def pages(path: Path, page_size: int) -> Iterable[bytes]:
    with path.open("rb") as stream:
        while chunk := stream.read(page_size):
            yield chunk


def tree_term(path: Path, page_size: int) -> tuple[str, int, int]:
    page_log = page_size.bit_length() - 1
    leaves: list[str] = []
    for chunk in pages(path, page_size):
        leaves.append(f"(Tree.leaf (PackedNat.ofNatLt 0x{int.from_bytes(chunk, 'little'):x} (by decide +kernel)) : Tree {page_log} 0)")
    if not leaves:
        leaves = [f"(Tree.zero : Tree {page_log} 0)"]
    target = 1 << (len(leaves) - 1).bit_length()
    leaves.extend([f"(Tree.zero : Tree {page_log} 0)"] * (target - len(leaves)))
    height = 0
    while len(leaves) > 1:
        child_height = height
        leaves = [f"(Tree.branch (height := {child_height}) {leaves[index]} {leaves[index + 1]} : Tree {page_log} {child_height + 1})"
                  for index in range(0, len(leaves), 2)]
        height += 1
    return leaves[0], page_log, height


def selected(rows: list[dict[str, str]], paths: list[str], prefixes: list[str]) -> list[dict[str, str]]:
    if not paths and not prefixes:
        chosen = rows
    else:
        wanted = set(paths)
        chosen = [row for row in rows if row["path"] in wanted or any(row["path"].startswith(prefix.rstrip("/") + "/") for prefix in prefixes)]
    return chosen


def generate(root: Path, output: Path, rows: list[dict[str, str]], options: argparse.Namespace,
             stats: dict) -> None:
    chosen = selected(rows, options.path, options.prefix)
    if not chosen:
        raise ValueError("selection is empty")
    if output.exists():
        raise FileExistsError(output)
    output.parent.mkdir(parents=True, exist_ok=True)
    temporary = Path(tempfile.mkdtemp(prefix=f".{output.name}-", dir=output.parent))
    try:
        module = f"Generated.LeanHdd.{options.name}"
        lean = temporary / (module.replace(".", "/") + ".lean")
        lean.parent.mkdir(parents=True, exist_ok=True)
        page_log = options.page_size.bit_length() - 1
        base_names = [ident(row["path"]) for row in chosen]
        collisions = {name for name in base_names if base_names.count(name) > 1}
        defs: list[tuple[str, str]] = []
        for row in chosen:
            name = ident(row["path"])
            if name in collisions:
                name += "_" + hashlib.sha256(row["path"].encode("utf-8")).hexdigest()[:10]
            defs.append((name, row["path"]))
        with lean.open("w", encoding="utf-8", newline="\n") as stream:
            stream.write("module\n\npublic import Silmaril.Machine.HDD.FilesystemPrototype.Thms\n\n")
            stream.write("@[expose] public section\n\nnamespace " + module + "\n\n")
            stream.write("open Silmaril.Machine.HDD Silmaril.Machine.HDD.FilesystemPrototype\n\n")
            for name, path in defs:
                term, actual_page_log, height = tree_term(root / path, options.page_size)
                if actual_page_log != page_log:
                    raise ValueError("page size must be a power of two")
                stream.write(f"def {name} : File {page_log} := ⟨{height}, { (root / path).stat().st_size },\n")
                stream.write(f"  ({term} : Tree {page_log} {height}), by decide +kernel⟩\n\n")
            stream.write(f"def source : SourceIdentity := {{ fossilId := {lean_string(FOSSIL_ID)},\n")
            stream.write(f"  manifestSha256 := {lean_string(stats['manifest_sha256'])}, trackedFileCount := {stats['tracked_file_count']},\n")
            stream.write(f"  trackedBytes := {stats['tracked_bytes']}, selectedFileCount := {len(defs)},\n")
            stream.write(f"  selectedBytes := {sum(row['bytes'] for row in chosen)} }}\n\n")
            stream.write("def root : Root " + str(page_log) + " := { source := source, entries := [\n")
            for index, (name, path) in enumerate(defs):
                comma = "," if index + 1 < len(defs) else ""
                parts = path.split("/")
                stream.write(f"  {{ path := {json.dumps(parts)}, file := {name} }}{comma}\n")
            stream.write("] }\n\nend " + module + "\n")
        stored_stats = dict(stats, verified=False)
        manifest = {"schema": SCHEMA, "schema_version": SCHEMA_VERSION, "source": {"fossil_id": FOSSIL_ID,
                    "archive_sha256": ARCHIVE_SHA256}, "generation": {"name": options.name,
                    "page_size": options.page_size, "paths": options.path, "prefixes": options.prefix},
                    "stats": stored_stats, "selected": [row["path"] for row in chosen]}
        (temporary / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        temporary.rename(output)
    finally:
        if temporary.exists():
            shutil.rmtree(temporary)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("census", "verify", "generate"))
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path, nargs="?")
    parser.add_argument("--page-size", type=int, default=512)
    parser.add_argument("--name", default="SqliteSourceTree")
    parser.add_argument("--path", action="append", default=[])
    parser.add_argument("--prefix", action="append", default=[])
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--manifest", type=Path, help="write the compact machine-readable census")
    args = parser.parse_args()
    if args.page_size <= 0 or args.page_size & (args.page_size - 1):
        parser.error("--page-size must be a positive power of two")
    uuid = (args.source / "manifest.uuid").read_text(encoding="utf-8").strip()
    if uuid != FOSSIL_ID:
        parser.error("manifest.uuid does not match the pinned SQLite 3.54.1 Fossil identity")
    rows = parse_manifest(args.source)
    manifest_sha256 = hashlib.sha256((args.source / "manifest").read_bytes()).hexdigest()
    stats = census(args.source, rows, args.command == "verify")
    stats["manifest_sha256"] = manifest_sha256
    if args.manifest:
        payload = {"schema": SCHEMA, "schema_version": SCHEMA_VERSION,
                   "source": {"fossil_id": FOSSIL_ID, "archive_sha256": ARCHIVE_SHA256,
                              "manifest_sha256": manifest_sha256},
                   "stats": stats, "files": rows}
        args.manifest.parent.mkdir(parents=True, exist_ok=True)
        args.manifest.write_text(json.dumps(payload, separators=(",", ":")) + "\n", encoding="utf-8")
    if args.command == "verify" and not stats["verification_ok"]:
        print(json.dumps(stats, indent=2))
        return 1
    if args.command == "verify" and args.output is not None:
        generated = json.loads((args.output / "manifest.json").read_text(encoding="utf-8"))
        generation = generated["generation"]
        check = argparse.Namespace(name=generation["name"], page_size=generation["page_size"],
                                   path=generation["paths"], prefix=generation["prefixes"])
        with tempfile.TemporaryDirectory(prefix="sqlite-source-verify-") as directory:
            expected = Path(directory) / "generated"
            generate(args.source, expected, rows, check, dict(stats, verified=False))
            compare_tree(args.output, expected)
        print(json.dumps({"generated_output_verified": True}, sort_keys=True))
    elif args.command == "generate" and not args.dry_run:
        if args.output is None:
            parser.error("generate requires OUTPUT")
        generate(args.source, args.output, rows, args, stats)
    print(json.dumps(stats, indent=2, sort_keys=True))
    return 0


def compare_tree(actual: Path, expected: Path) -> None:
    actual_files = sorted(path.relative_to(actual) for path in actual.rglob("*") if path.is_file())
    expected_files = sorted(path.relative_to(expected) for path in expected.rglob("*") if path.is_file())
    if actual_files != expected_files:
        raise ValueError("generated output path inventory differs")
    for relative in expected_files:
        if (actual / relative).read_bytes() != (expected / relative).read_bytes():
            raise ValueError(f"generated output differs: {relative}")


if __name__ == "__main__":
    raise SystemExit(main())
