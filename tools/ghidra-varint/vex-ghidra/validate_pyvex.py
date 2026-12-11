#!/usr/bin/env python3
"""External PyVEX / LibVEX validation for all VEX IRSBs emitted by Lean translators.

Exports the four concrete emitted VEX block lists from Lean:
  1. `ghidraLengthFixtureAsVex` (10 blocks, real Ghidra length p-code -> VEX)
  2. `lengthRoundTripVGV`        (5 blocks, LibVEX -> LengthBlockPacket -> VEX)
  3. `ghidraCodecFixtureAsVex`  (194 blocks, real Ghidra codec p-code -> VEX)
  4. `codecRoundTripVGV`         (9 blocks, LibVEX -> CodecBlockPacket -> VEX)

For every block, verifies:
  - Package versions match `requirements.txt`
  - Exact PyVEX `IRSB.typecheck()` (op_arg_types, tyenv, IMark contiguity, no pre-mark stmts)
  - Exact C LibVEX `sanityCheckIRSB(..., require_flatness=True, guest_word_size=Ity_I64)`
    (strict flat IR, SSA single-def/def-before-use, native LibVEX op/type signatures)
  - Negative controls: malformed blocks fail PyVEX `IRSB.typecheck()` as expected.

Note: external PyVEX/LibVEX validation checks structural IR conformance against
the pinned Valgrind LibVEX C checker; semantic equivalence is proved inside Lean.
"""

import importlib.metadata
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import archinfo
import pyvex
from pyvex import const, expr, ffi, pvc, stmt

HERE = Path(__file__).resolve().parent
GHIDRA_DIR = HERE.parent
REPO_ROOT = GHIDRA_DIR.parents[1]

LEAN_DUMP_DRIVER = r"""
import Silmaril.Machine.Ghidra.Varint.VexGhidra.TranslateLength
import Silmaril.Machine.Ghidra.Varint.VexGhidra.TranslateCodec
import Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture
import Silmaril.Machine.Ghidra.Varint.Fixture
import Silmaril.Machine.Ghidra.Varint.Codec.Fixture

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.VexGhidra

def escStr (s : String) : String := "\"" ++ s ++ "\""

partial def exprToJson : Vex.Raw.Expr → String
  | .const w v => s!"\{\"tag\":\"const\",\"w\":{w},\"v\":{v}}"
  | .get off w => s!"\{\"tag\":\"get\",\"off\":{off},\"w\":{w}}"
  | .tmp id => s!"\{\"tag\":\"tmp\",\"id\":{id}}"
  | .op name args =>
    let as := String.intercalate "," (args.map exprToJson)
    s!"\{\"tag\":\"op\",\"name\":{escStr name},\"args\":[{as}]}"
  | .load endn w addr =>
    let e := match endn with | .le => "Iend_LE" | .be => "Iend_BE"
    s!"\{\"tag\":\"load\",\"end\":{escStr e},\"w\":{w},\"addr\":{exprToJson addr}}"
  | .ite c t f => s!"\{\"tag\":\"ite\",\"c\":{exprToJson c},\"t\":{exprToJson t},\"f\":{exprToJson f}}"
  | .ccall name rw args =>
    let as := String.intercalate "," (args.map exprToJson)
    s!"\{\"tag\":\"ccall\",\"name\":{escStr name},\"rw\":{rw},\"args\":[{as}]}"
  | .«opaque» desc _ => s!"\{\"tag\":\"opaque\",\"desc\":{escStr desc}}"

def stmtToJson : Vex.Raw.Stmt → String
  | .mark a l d => s!"\{\"tag\":\"mark\",\"addr\":{a},\"len\":{l},\"delta\":{d}}"
  | .wrTmp id e => s!"\{\"tag\":\"wrTmp\",\"id\":{id},\"data\":{exprToJson e}}"
  | .put off e => s!"\{\"tag\":\"put\",\"off\":{off},\"data\":{exprToJson e}}"
  | .store endn a d =>
    let e := match endn with | .le => "Iend_LE" | .be => "Iend_BE"
    s!"\{\"tag\":\"store\",\"end\":{escStr e},\"addr\":{exprToJson a},\"data\":{exprToJson d}}"
  | .abiHint b l n => s!"\{\"tag\":\"abiHint\",\"base\":{exprToJson b},\"len\":{l},\"nia\":{exprToJson n}}"
  | .exit g d jk o => s!"\{\"tag\":\"exit\",\"guard\":{exprToJson g},\"dst\":{d},\"jk\":{escStr jk},\"offsIP\":{o}}"
  | .«opaque» desc _ => s!"\{\"tag\":\"opaque\",\"desc\":{escStr desc}}"

def blockToJson (b : Vex.Raw.Block) : String :=
  let ts := String.intercalate "," (b.types.map toString)
  let ss := String.intercalate "," (b.statements.map stmtToJson)
  s!"\{\"addr\":{b.address},\"types\":[{ts}],\"stmts\":[{ss}],\"next\":{exprToJson b.next},\"jk\":{escStr b.jumpKind},\"offsIP\":{b.ipOffset}}"

def blocksToJson (bs : List Vex.Raw.Block) : String :=
  "[" ++ String.intercalate "," (bs.map blockToJson) ++ "]"

def expectOk {α : Type} (label : String) : Except BridgeError α → IO α
  | .ok a => pure a
  | .error e => throw <| IO.userError s!"{label} failed: {repr e}"

def main : IO Unit := do
  let ghidraLenVex ← expectOk "ghidraLengthToVex" (ghidraLengthToVex code)
  let vexLenPkts ← expectOk "vexToGhidraLengthPackets" (vexToGhidraLengthPackets Fixture.vexLengthBlocks)
  let lenVgv ← expectOk "ghidraLengthPacketsToVex" (ghidraLengthPacketsToVex vexLenPkts)
  let ghidraCodecVex ← expectOk "ghidraCodecToVex" (ghidraCodecToVex Codec.code)
  let vexCodecPkts ← expectOk "vexToGhidraCodecPackets" (vexToGhidraCodecPackets Fixture.vexCodecShortBlocks)
  let codecVgv ← expectOk "ghidraCodecPacketsToVex" (ghidraCodecPacketsToVex vexCodecPkts)
  IO.println ("{" ++
    "\"ghidraLenVex\":" ++ blocksToJson ghidraLenVex ++ "," ++
    "\"lenVgv\":" ++ blocksToJson lenVgv ++ "," ++
    "\"ghidraCodecVex\":" ++ blocksToJson ghidraCodecVex ++ "," ++
    "\"codecVgv\":" ++ blocksToJson codecVgv ++
    "}")
"""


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


def width_ty(w: int) -> str:
    return {1: "Ity_I1", 8: "Ity_I8", 16: "Ity_I16", 32: "Ity_I32", 64: "Ity_I64"}[w]


def mk_py_const(w: int, v: int):
    cls = {1: const.U1, 8: const.U8, 16: const.U16, 32: const.U32, 64: const.U64}[w]
    return cls(v)


def c_ty(w: int):
    return getattr(pvc, width_ty(w))


def c_const(w: int, v: int):
    fn = {1: pvc.IRConst_U1, 8: pvc.IRConst_U8, 16: pvc.IRConst_U16, 32: pvc.IRConst_U32, 64: pvc.IRConst_U64}[w]
    return fn(v)


def export_emitted_json() -> dict:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(LEAN_DUMP_DRIVER)
        driver_path = Path(tf.name)
    try:
        res = subprocess.run(
            ["lake", "-d", str(GHIDRA_DIR), "env", "lean", "--run", str(driver_path)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=True,
        )
        return json.loads(res.stdout)
    finally:
        driver_path.unlink(missing_ok=True)


def run_negative_pyvex_controls(arch: archinfo.ArchAMD64) -> None:
    # 1. Statement before first IMark must fail PyVEX typecheck
    tyenv = pyvex.block.IRTypeEnv(arch, ["Ity_I64"])
    bad_pre_mark = pyvex.IRSB.empty_block(
        arch,
        0,
        statements=[stmt.WrTmp(0, expr.Const(const.U64(1))), stmt.IMark(0, 3, 0)],
        nxt=expr.Const(const.U64(3)),
        tyenv=tyenv,
        jumpkind="Ijk_Boring",
    )
    assert not bad_pre_mark.typecheck(), "expected pre-mark stmt to fail PyVEX typecheck"

    # 2. Width mismatch in WrTmp must fail PyVEX typecheck
    tyenv2 = pyvex.block.IRTypeEnv(arch, ["Ity_I32"])
    bad_ty = pyvex.IRSB.empty_block(
        arch,
        0,
        statements=[stmt.IMark(0, 3, 0), stmt.WrTmp(0, expr.Const(const.U64(1)))],
        nxt=expr.Const(const.U64(3)),
        tyenv=tyenv2,
        jumpkind="Ijk_Boring",
    )
    assert not bad_ty.typecheck(), "expected width mismatch to fail PyVEX typecheck"

    # 3. Gapped IMarks must fail PyVEX typecheck
    tyenv3 = pyvex.block.IRTypeEnv(arch, [])
    bad_gap = pyvex.IRSB.empty_block(
        arch,
        0,
        statements=[stmt.IMark(0, 3, 0), stmt.IMark(5, 2, 0)],
        nxt=expr.Const(const.U64(7)),
        tyenv=tyenv3,
        jumpkind="Ijk_Boring",
    )
    assert not bad_gap.typecheck(), "expected gapped IMarks to fail PyVEX typecheck"


def main() -> int:
    check_packages()
    arch = archinfo.ArchAMD64()
    # Initialize LibVEX and extract real amd64g_calculate_condition IRCallee metadata.
    length_bytes = bytes.fromhex((GHIDRA_DIR / "length.hex").read_text().strip())
    sample_irsb = pyvex.lift(length_bytes, 0, arch)
    sample_cee = None
    for s in sample_irsb.statements:
        if isinstance(s, stmt.WrTmp) and isinstance(s.data, expr.CCall):
            sample_cee = s.data.cee
            break
    if sample_cee is None:
        raise SystemExit("could not locate amd64g_calculate_condition IRCallee in length fixture")

    run_negative_pyvex_controls(arch)

    data = export_emitted_json()
    c_bufs: list = []

    def mk_py_expr(e: dict):
        t = e["tag"]
        if t == "const":
            return expr.Const(mk_py_const(e["w"], e["v"]))
        if t == "get":
            return expr.Get(e["off"], width_ty(e["w"]))
        if t == "tmp":
            return expr.RdTmp(e["id"])
        if t == "op":
            args = [mk_py_expr(a) for a in e["args"]]
            if len(args) == 1:
                return expr.Unop(e["name"], args)
            if len(args) == 2:
                return expr.Binop(e["name"], args)
            if len(args) == 3:
                return expr.Triop(e["name"], args)
            raise ValueError(f"unsupported op arity {len(args)}")
        if t == "load":
            return expr.Load(e["end"], width_ty(e["w"]), mk_py_expr(e["addr"]))
        if t == "ite":
            return expr.ITE(mk_py_expr(e["c"]), mk_py_expr(e["t"]), mk_py_expr(e["f"]))
        if t == "ccall":
            if e["name"] != sample_cee.name:
                raise ValueError(f"unexpected CCall callee {e['name']}")
            return expr.CCall(width_ty(e["rw"]), sample_cee, [mk_py_expr(a) for a in e["args"]])
        raise ValueError(f"unsupported expr tag {t}")

    def mk_py_stmt(s: dict):
        t = s["tag"]
        if t == "mark":
            return stmt.IMark(s["addr"], s["len"], s["delta"])
        if t == "wrTmp":
            return stmt.WrTmp(s["id"], mk_py_expr(s["data"]))
        if t == "put":
            return stmt.Put(mk_py_expr(s["data"]), s["off"])
        if t == "store":
            return stmt.Store(mk_py_expr(s["addr"]), mk_py_expr(s["data"]), s["end"])
        if t == "abiHint":
            return stmt.AbiHint(mk_py_expr(s["base"]), s["len"], mk_py_expr(s["nia"]))
        if t == "exit":
            return stmt.Exit(mk_py_expr(s["guard"]), const.U64(s["dst"]), s["jk"], s["offsIP"])
        raise ValueError(f"unsupported stmt tag {t}")

    def c_expr(e: dict):
        t = e["tag"]
        if t == "const":
            return pvc.IRExpr_Const(c_const(e["w"], e["v"]))
        if t == "get":
            return pvc.IRExpr_Get(e["off"], c_ty(e["w"]))
        if t == "tmp":
            return pvc.IRExpr_RdTmp(e["id"])
        if t == "op":
            op = getattr(pvc, e["name"])
            args = [c_expr(a) for a in e["args"]]
            if len(args) == 1:
                return pvc.IRExpr_Unop(op, args[0])
            if len(args) == 2:
                return pvc.IRExpr_Binop(op, args[0], args[1])
            raise ValueError(f"unsupported C op arity {len(args)}")
        if t == "load":
            return pvc.IRExpr_Load(getattr(pvc, e["end"]), c_ty(e["w"]), c_expr(e["addr"]))
        if t == "ite":
            return pvc.IRExpr_ITE(c_expr(e["c"]), c_expr(e["t"]), c_expr(e["f"]))
        if t == "ccall":
            cname = ffi.new("char[]", e["name"].encode())
            c_bufs.append(cname)
            cee = pvc.mkIRCallee(0, cname, ffi.cast("void*", 0x1000))
            cargs = [c_expr(a) for a in e["args"]]
            vec = getattr(pvc, f"mkIRExprVec_{len(cargs)}")(*cargs)
            return pvc.IRExpr_CCall(cee, c_ty(e["rw"]), vec)
        raise ValueError(f"unsupported C expr tag {t}")

    def c_stmt(s: dict):
        t = s["tag"]
        if t == "mark":
            return pvc.IRStmt_IMark(s["addr"], s["len"], s["delta"])
        if t == "wrTmp":
            return pvc.IRStmt_WrTmp(s["id"], c_expr(s["data"]))
        if t == "put":
            return pvc.IRStmt_Put(s["off"], c_expr(s["data"]))
        if t == "store":
            return pvc.IRStmt_Store(getattr(pvc, s["end"]), c_expr(s["addr"]), c_expr(s["data"]))
        if t == "abiHint":
            return pvc.IRStmt_AbiHint(c_expr(s["base"]), s["len"], c_expr(s["nia"]))
        if t == "exit":
            return pvc.IRStmt_Exit(c_expr(s["guard"]), getattr(pvc, s["jk"]), c_const(64, s["dst"]), s["offsIP"])
        raise ValueError(f"unsupported C stmt tag {t}")

    expected_counts = {
        "ghidraLenVex": 10,
        "lenVgv": 5,
        "ghidraCodecVex": 194,
        "codecVgv": 9,
    }
    total = 0
    for name, expected in expected_counts.items():
        blocks = data[name]
        if len(blocks) != expected:
            raise SystemExit(f"{name}: expected {expected} blocks, got {len(blocks)}")
        for idx, b in enumerate(blocks):
            tyenv = pyvex.block.IRTypeEnv(arch, [width_ty(w) for w in b["types"]])
            stmts = [mk_py_stmt(s) for s in b["stmts"]]
            nxt = mk_py_expr(b["next"])
            irsb = pyvex.IRSB.empty_block(
                arch, b["addr"], statements=stmts, nxt=nxt, tyenv=tyenv, jumpkind=b["jk"]
            )
            if irsb.offsIP != b["offsIP"]:
                raise SystemExit(f"{name}[{idx}]: offsIP mismatch {irsb.offsIP} != {b['offsIP']}")
            if not irsb.typecheck():
                raise SystemExit(f"{name}[{idx}] addr={b['addr']:#x}: PyVEX IRSB.typecheck() failed")

            c_irsb = pvc.emptyIRSB()
            for w in b["types"]:
                pvc.newIRTemp(c_irsb.tyenv, c_ty(w))
            for s in b["stmts"]:
                pvc.addStmtToIRSB(c_irsb, c_stmt(s))
            c_irsb.next = c_expr(b["next"])
            c_irsb.jumpkind = getattr(pvc, b["jk"])
            c_irsb.offsIP = b["offsIP"]
            pvc.sanityCheckIRSB(c_irsb, b"silmaril", 1, pvc.Ity_I64)
            total += 1
        print(f"OK {name}: {len(blocks)}/{len(blocks)} PyVEX typecheck + LibVEX sanityCheckIRSB(flat=True)")

    print(f"ALL OK: {total} emitted VEX blocks + 3 PyVEX negative controls validated.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
