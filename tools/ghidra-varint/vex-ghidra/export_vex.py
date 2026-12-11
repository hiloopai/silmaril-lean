#!/usr/bin/env python3
"""Lift the pinned SQLite varint bytes with LibVEX/PyVEX into Lean Raw.Block fixtures.

Reads only the existing pinned byte hex fixtures:
  - tools/ghidra-varint/length.hex (33 bytes, sqlite3VarintLen)
  - tools/ghidra-varint/codec/codec.hex (784 bytes, sqlite3PutVarint / sqlite3GetVarint)

Checks SHA-256 digests of both byte files and verifies installed package versions
against requirements.txt before emitting verbatim LibVEX IRSBs (no rewrites).
"""

import argparse
import hashlib
import importlib.metadata
import json
from pathlib import Path
import re
import sys

import archinfo
import pyvex

HERE = Path(__file__).resolve().parent
GHIDRA_DIR = HERE.parent
REPO_ROOT = GHIDRA_DIR.parents[1]

LENGTH_HEX = GHIDRA_DIR / "length.hex"
CODEC_HEX = GHIDRA_DIR / "codec" / "codec.hex"
FIXTURE_LEAN = REPO_ROOT / "Silmaril" / "Machine" / "Ghidra" / "Varint" / "VexGhidra" / "Fixture.lean"

EXPECTED_LENGTH_BYTES_SHA256 = "dfc3f00883926a730c471575e548128850d6ca6c0d41d5c749a6f7296262ae1d"
EXPECTED_CODEC_BYTES_SHA256 = "160d859e26b32a4ae9ccad2024703abcbcb25391b0a8a1f2ba99cc16c58fed81"

LENGTH_ADDRS = [0, 11, 16, 25, 32]
# Short put (192..256, including jump stub at 207) and short get (272..306, 543..572)
CODEC_SHORT_ADDRS = [192, 198, 207, 216, 248, 272, 292, 543, 552]


def check_packages() -> None:
    reqs = (HERE / "requirements.txt").read_text().splitlines()
    for line in reqs:
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        req = line.split()[0]
        pkg, ver = req.split("==")
        actual = importlib.metadata.version(pkg)
        if actual != ver:
            raise SystemExit(f"package version mismatch for {pkg}: expected {ver}, got {actual}")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def parse_width(ty: str) -> int:
    m = re.fullmatch(r"Ity_I(\d+)", ty)
    if m is None:
        raise ValueError(f"unsupported non-integer VEX type: {ty}")
    return int(m[1])


def parse_endian(end: str) -> str:
    if end == "Iend_LE":
        return ".le"
    if end == "Iend_BE":
        return ".be"
    raise ValueError(f"unknown endianness: {end}")


def lean_list(items: list[str]) -> str:
    return "[" + ", ".join(items) + "]"


def render_expr(e) -> str:
    if isinstance(e, pyvex.expr.Const):
        return f".const {parse_width(e.con.type)} {e.con.value:#x}"
    if isinstance(e, pyvex.expr.Get):
        return f".get {e.offset} {parse_width(e.ty)}"
    if isinstance(e, pyvex.expr.RdTmp):
        return f".tmp {e.tmp}"
    if isinstance(e, (pyvex.expr.Unop, pyvex.expr.Binop, pyvex.expr.Triop, pyvex.expr.Qop)):
        return f".op {json.dumps(e.op)} {lean_list([render_expr(a) for a in e.args])}"
    if isinstance(e, pyvex.expr.Load):
        return f".load {parse_endian(e.end)} {parse_width(e.ty)} ({render_expr(e.addr)})"
    if isinstance(e, pyvex.expr.ITE):
        return (
            f".ite ({render_expr(e.cond)}) ({render_expr(e.iftrue)}) ({render_expr(e.iffalse)})"
        )
    if isinstance(e, pyvex.expr.CCall):
        return (
            f".ccall {json.dumps(e.cee.name)} {parse_width(e.retty)} "
            f"{lean_list([render_expr(a) for a in e.args])}"
        )
    raise ValueError(f"unhandled VEX expression: {e.tag}: {e}")


def render_stmt(s) -> str:
    if isinstance(s, pyvex.stmt.IMark):
        return f".mark {s.addr:#x} {s.len} {s.delta}"
    if isinstance(s, pyvex.stmt.WrTmp):
        return f".wrTmp {s.tmp} ({render_expr(s.data)})"
    if isinstance(s, pyvex.stmt.Put):
        return f".put {s.offset} ({render_expr(s.data)})"
    if isinstance(s, pyvex.stmt.Store):
        return f".store {parse_endian(s.end)} ({render_expr(s.addr)}) ({render_expr(s.data)})"
    if isinstance(s, pyvex.stmt.AbiHint):
        return f".abiHint ({render_expr(s.base)}) {s.len} ({render_expr(s.nia)})"
    if isinstance(s, pyvex.stmt.Exit):
        if s.dst.type != "Ity_I64":
            raise ValueError(f"non-I64 exit target: {s.dst}")
        return f".exit ({render_expr(s.guard)}) {s.dst.value:#x} {json.dumps(s.jk)} {s.offsIP}"
    raise ValueError(f"unhandled VEX statement: {s.tag}: {s}")


def render_block(def_name: str, irsb: pyvex.IRSB) -> list[str]:
    types = [str(parse_width(t)) for t in irsb.tyenv.types]
    lines = [
        f"def {def_name} : Vex.Raw.Block where",
        f"  address := {irsb.addr:#x}",
        f"  types := {lean_list(types)}",
        "  statements := [",
    ]
    if irsb.statements:
        lines.append(",\n".join(f"    {render_stmt(s)}" for s in irsb.statements))
    lines.extend([
        "  ]",
        f"  next := {render_expr(irsb.next)}",
        f"  jumpKind := {json.dumps(irsb.jumpkind)}",
        f"  ipOffset := {irsb.offsIP}",
        "",
    ])
    return lines


def load_hex_bytes(path: Path, expected_sha: str) -> bytes:
    data = bytes.fromhex("".join(path.read_text().split()))
    actual = sha256_hex(data)
    if actual != expected_sha:
        raise SystemExit(
            f"byte digest mismatch for {path}: expected {expected_sha}, got {actual}"
        )
    return data


def generate() -> str:
    check_packages()
    length_data = load_hex_bytes(LENGTH_HEX, EXPECTED_LENGTH_BYTES_SHA256)
    codec_data = load_hex_bytes(CODEC_HEX, EXPECTED_CODEC_BYTES_SHA256)
    arch = archinfo.ArchAMD64()

    lines = [
        "module",
        "",
        "public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Vex",
        "",
        "/-! # Pinned LibVEX IRSB fixtures lifted from identical SQLite varint bytes",
        "",
        "Generated verbatim by `tools/ghidra-varint/vex-ghidra/export_vex.py` using",
        "`pyvex==9.2.179` / `archinfo==9.2.179` (`ArchAMD64()`, `opt_level=1`,",
        "`strict_block_end=True`) directly from:",
        f"- `tools/ghidra-varint/length.hex` ({len(length_data)} bytes, SHA-256 `{EXPECTED_LENGTH_BYTES_SHA256}`)",
        f"- `tools/ghidra-varint/codec/codec.hex` ({len(codec_data)} bytes, SHA-256 `{EXPECTED_CODEC_BYTES_SHA256}`)",
        "-/",
        "",
        "@[expose] public section",
        "",
        "namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture",
        "",
        f'def lengthBytesSha256 : String := "{EXPECTED_LENGTH_BYTES_SHA256}"',
        f'def codecBytesSha256 : String := "{EXPECTED_CODEC_BYTES_SHA256}"',
        "",
    ]

    len_names = []
    for addr in LENGTH_ADDRS:
        irsb = pyvex.IRSB(length_data[addr:], addr, arch, opt_level=1, strict_block_end=True)
        name = f"lengthBlock{addr}"
        len_names.append(name)
        lines.extend(render_block(name, irsb))

    lines.append(f"def vexLengthBlocks : List Vex.Raw.Block := {lean_list(len_names)}")
    lines.append("")

    # Also capture the real opt_level=0 lift of length block 0 as a negative control
    # demonstrating fail-closed rejection of indirect unpropagated `NEXT = t23`.
    irsb_opt0 = pyvex.IRSB(length_data[0:], 0, arch, opt_level=0, strict_block_end=True)
    lines.extend(render_block("lengthBlock0Opt0", irsb_opt0))

    codec_names = []
    for addr in CODEC_SHORT_ADDRS:
        irsb = pyvex.IRSB(codec_data[addr:], addr, arch, opt_level=1, strict_block_end=True)
        name = f"codecBlock{addr}"
        codec_names.append(name)
        lines.extend(render_block(name, irsb))

    lines.append(f"def vexCodecShortBlocks : List Vex.Raw.Block := {lean_list(codec_names)}")
    lines.append("")
    lines.append("end Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture")
    lines.append("")
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Verify Fixture.lean matches fresh PyVEX output")
    args = parser.parse_args()
    rendered = generate()
    if args.check:
        if not FIXTURE_LEAN.exists():
            raise SystemExit(f"missing fixture: {FIXTURE_LEAN}")
        current = FIXTURE_LEAN.read_text()
        if current != rendered:
            raise SystemExit(f"stale VEX fixture: {FIXTURE_LEAN}")
        print(f"Fresh LibVEX capture matches {FIXTURE_LEAN.relative_to(REPO_ROOT)} byte-for-byte")
    else:
        FIXTURE_LEAN.parent.mkdir(parents=True, exist_ok=True)
        FIXTURE_LEAN.write_text(rendered)
        print(f"Wrote {FIXTURE_LEAN.relative_to(REPO_ROOT)} ({len(rendered)} bytes)")


if __name__ == "__main__":
    main()
