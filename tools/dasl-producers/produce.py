"""Generate native fixtures and the versioned record-layout conversion."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from layout import SCHEMA as LAYOUT_SCHEMA, convert

HERE = Path(__file__).resolve().parent
TARGET = "x86_64-unknown-linux-gnu"
CLANG_VERSION = "Debian clang version 19.1.7 (3+b1)"
CLANG_PACKAGE = "1:19.1.7-3+b1"
LEAN_VERSION = ("Lean (version 4.37.0-nightly-2026-11-05, x86_64-unknown-linux-gnu, "
                "commit 67dafde474fbaf278d6d7f822068549bf6e532fa, Release)")
CLANG = ["clang-19", "--no-default-config", f"--target={TARGET}", "-x", "c", "-std=c17",
         "-ffreestanding", "-nostdinc", "-Werror", "-fsyntax-only"]
AST = ["-Xclang", "-ast-dump=json"]
LAYOUT = ["-Xclang", "-fdump-record-layouts-complete"]
SIMPLE = LAYOUT + ["-Xclang", "-fdump-record-layouts-simple"]
LEAN = ["lean", "-DautoImplicit=false", "-DwarningAsError=true", "Export.lean"]
LEAN_NDJSON = "silmaril.dasl-producers.lean-ndjson/1"
NATIVE_AST = "silmaril.dasl-producers.clang-ast/1"
STABLE_AST = "silmaril.dasl-producers.clang-ast-stable-ids/1"
MANIFEST = "silmaril.dasl-producers.manifest/1"
TAGS = ("struct PacketHeader", "union PacketPayload", "struct Packet")
SYMBOL = re.compile(r"\b(?:Sample|PacketHeader|PacketPayload|Packet|packet_score)\b")

# Pointer-valued fields in LLVM 19's JSONNodeDumper. Match full JSON member lines
# so the transform leaves string literals, numeric lexemes and whitespace alone.
POINTER = re.compile(
    rb'^( *"(?:id|firstRedecl|previousDecl|parentDeclContextId|typeAliasDeclId|'
    rb'referencedMemberDecl|labelDeclId|temp|declId|targetLabelDeclId)": ")'
    rb'(0x[0-9a-f]+)(",?\n)$'
)

ENV = {k: v for k, v in os.environ.items() if k not in {"CCC_OVERRIDE_OPTIONS", "CPATH", "C_INCLUDE_PATH",
                       "LEAN_PATH", "LEAN_SYSROOT"}}
ENV["LC_ALL"] = "C"


def command(argv, cwd=HERE, output=None):
    if output is None:
        return subprocess.check_output(argv, cwd=cwd, env=ENV).decode("utf-8")
    with output.open("wb") as stream:
        subprocess.run(argv, cwd=cwd, env=ENV, stdout=stream, check=True)


def require_toolchains(with_lean):
    packages = ["clang-19", "libclang-cpp19", "libllvm19"]
    versions = command(["dpkg-query", "-W", "-f=${Version} ${Architecture}\n", *packages]).splitlines()
    if versions != [f"{CLANG_PACKAGE} amd64"] * len(packages):
        raise ValueError(f"expected Debian amd64 LLVM packages {CLANG_PACKAGE}, got {versions}")
    if command(["clang-19", "--version"]).splitlines()[0] != CLANG_VERSION:
        raise ValueError(f"expected {CLANG_VERSION}")
    if command(CLANG[:3] + ["-print-target-triple"]).strip() != TARGET:
        raise ValueError(f"expected Clang target {TARGET}")
    if with_lean and command(["lean", "--version"]).strip() != LEAN_VERSION:
        raise ValueError(f"expected {LEAN_VERSION}")


def identity(path):
    with path.open("rb") as stream:
        return {"path": path.name, "sha256": hashlib.file_digest(stream, "sha256").hexdigest()}


def clang_invocation(argv, source):
    return {"tool": CLANG_VERSION, "target": TARGET, "argv": argv, "source": identity(source)}


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def write_manifest(out, entries):
    write_json(out / "manifest.json", {"schema": MANIFEST, "artifacts": entries})


def stable_ast(source, output):
    """Copy native stdout, replacing non-null pointer strings in encounter order."""
    ids = {}
    with source.open("rb") as raw, output.open("wb") as stable:
        for line in raw:
            match = POINTER.fullmatch(line)
            if match is not None and match[2] != b"0x0":
                pointer = match[2]
                if pointer not in ids:
                    ids[pointer] = f"0x{len(ids) + 1:x}".encode("ascii")
                line = match[1] + ids[pointer] + match[3]
            stable.write(line)


def produce_ast(out, source):
    argv = CLANG + AST + [source.name]
    path = out / "clang-ast.json"
    command(argv, cwd=source.parent, output=path)
    return {"format": NATIVE_AST, "file": identity(path), **clang_invocation(argv, source)}


def produce_fixtures(out):
    source = HERE / "packet.c"
    ast = produce_ast(out, source)

    layout_path = out / "clang-layout.txt"
    argv = CLANG + LAYOUT + [source.name]
    command(argv, output=layout_path)
    raw = layout_path.read_text(encoding="utf-8")
    provenance = {**clang_invocation(argv, source), "dump": identity(layout_path)}
    simple = command(CLANG + SIMPLE + [source.name])
    ast_root = json.loads((out / "clang-ast.json").read_bytes())
    layout = convert(raw, simple, ast_root, provenance, TAGS)
    layout_json = out / "clang-layout.json"
    write_json(layout_json, layout)

    command(CLANG + ["target-check.c"])
    lean_path = out / "lean.ndjson"
    command(LEAN, output=lean_path)
    write_manifest(out, [
        ast,
        {"format": LAYOUT_SCHEMA, "file": identity(layout_json)},
        {"format": LEAN_NDJSON, "file": identity(lean_path),
         "tool": LEAN_VERSION, "argv": LEAN, "source": identity(HERE / "Export.lean")},
    ])


def produce_large_ast(out, copies, with_stable_ids):
    source = out / "packet-many.c"
    template = (HERE / "packet.c").read_text(encoding="utf-8")
    with source.open("w", encoding="utf-8", newline="\n") as dest:
        for i in range(copies):
            dest.write(SYMBOL.sub(lambda m: f"{m[0]}_{i:04d}", template))
            dest.write("\n")
    ast = produce_ast(out, source)
    entries = [ast]
    if with_stable_ids:
        path = out / "clang-ast-stable.json"
        stable_ast(out / ast["file"]["path"], path)
        entries.append({"format": STABLE_AST, "file": identity(path), "source": ast["file"]})
    write_manifest(out, entries)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="recipe", required=True)
    fixture = sub.add_parser("fixtures", help="generate the small Clang and Lean fixtures")
    fixture.add_argument("out", type=Path)
    ast = sub.add_parser("ast", help="generate a deterministic C translation unit and dump its AST")
    ast.add_argument("out", type=Path)
    ast.add_argument("--copies", type=int, default=512)
    ast.add_argument("--stable-ids", action="store_true", help="also emit a byte-stable AST copy")
    args = parser.parse_args()
    if args.recipe == "ast" and args.copies < 1:
        parser.error("--copies must be positive")
    out = args.out.resolve()
    if out.exists():
        parser.error("OUT must be a new directory")
    out.parent.mkdir(parents=True, exist_ok=True)
    require_toolchains(args.recipe == "fixtures")
    with tempfile.TemporaryDirectory(prefix=".dasl-producer-", dir=out.parent) as temp:
        staged = Path(temp) / "output"
        staged.mkdir()
        if args.recipe == "fixtures":
            produce_fixtures(staged)
        else:
            produce_large_ast(staged, args.copies, args.stable_ids)
        staged.rename(out)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"producer: {error}")
