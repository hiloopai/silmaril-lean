#!/usr/bin/env python3
"""Make a reversible module-system view of the pinned legacy Lean sources.

The generated model and support inputs are never written. Only imports,
visibility and the pinned match_bv elaborator's phase annotations may change.
"""

import argparse
from pathlib import Path
import re
import shutil

MODULE = b"module\n\n"
PUBLIC = b"\n@[expose] public section\n\n"
IMPORT = re.compile(rb"^import ([A-Za-z][A-Za-z0-9_.]*)\n", re.M)
COMMENT = re.compile(rb"/-(?:.|\n)*?-/|--[^\n]*")
BV_META = (
    b"def BVPatComp.length ",
    b"def BVPatComp.toBVLit? ",
    b"def BVPatComp.toBVVar? ",
    b"def BVPat.getComponents ",
    b"def BVPat.length ",
    b"def declBVPatVars ",
    b"def genBVPatMatchTest ",
    b"def checkBVPatLengths ",
    b"partial\ndef elabMatchBv ",
)


def translate(source, path):
    imports = list(IMPORT.finditer(source))
    cut = imports[-1].end() if imports else 0
    header, body = source[:cut], source[cut:]
    if IMPORT.sub(b"", COMMENT.sub(b"", header)).strip() or re.search(
        rb"^(?:module|prelude|(?:public |meta )?import)\b", body, re.M
    ):
        raise ValueError(f"unexpected import header: {path}")

    is_bv = path == Path("Sail/BitVec.lean")
    meta_imports = (
        (b"Lean.Elab.Term", b"Lean.Meta.Reduce") if is_bv else
        (b"Lean",) if path == Path("LengthTarget.lean") else ()
    )
    for dep in meta_imports:
        if sum(i[1] == dep for i in imports) != 1:
            raise ValueError(f"missing or repeated meta dependency {dep!r} in {path}")

    header = IMPORT.sub(
        lambda i: b"public " + i[0] + (
            b"public meta " + i[0] if i[1] in meta_imports else b""
        ), header
    )
    if is_bv:
        for item in BV_META:
            old = b"\n" + item
            if body.count(old) != 1:
                raise ValueError(f"missing or repeated elaborator helper {item!r}")
            body = body.replace(old, b"\nmeta " + item, 1)
    return MODULE + header + PUBLIC + body


def recover(staged, path):
    """Strip just the added annotations; compare the complete original bytes."""
    if not staged.startswith(MODULE) or staged.count(PUBLIC) != 1:
        raise ValueError(f"missing or repeated module markers: {path}")
    header, body = staged[len(MODULE):].split(PUBLIC)
    header = re.sub(rb"^public meta import [A-Za-z][A-Za-z0-9_.]*\n", b"", header, flags=re.M)
    header = re.sub(rb"^public import ", b"import ", header, flags=re.M)
    if path == Path("Sail/BitVec.lean"):
        for item in BV_META:
            body = body.replace(b"\nmeta " + item, b"\n" + item, 1)
    return header + body


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--library", help="stage this Lean library and its package files")
    args = parser.parse_args()
    args.destination.mkdir(parents=True, exist_ok=False)
    if args.library:
        files = [args.source / (args.library + ".lean"),
                 *sorted((args.source / args.library).rglob("*.lean"))]
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            src = args.source / name
            if src.is_file():
                shutil.copyfile(src, args.destination / name)
    else:
        files = sorted(args.source.glob("*.lean"))
    if not files:
        raise ValueError(f"no Lean sources in {args.source}")
    for src in files:
        path = src.relative_to(args.source)
        dest = args.destination / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        original = src.read_bytes()
        dest.write_bytes(translate(original, path))
        if recover(dest.read_bytes(), path) != original:
            raise ValueError(f"module staging changed source bytes in {path}")
    print(f"Module staging: {len(files)} {args.library or 'proof'} sources recovered byte-for-byte")


if __name__ == "__main__":
    main()
