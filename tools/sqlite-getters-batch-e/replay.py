#!/usr/bin/env python3
"""Bind and replay guarded stock SQLite getters at their exact final ELF extents."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import copy
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / "tools" / tool) for tool in ("sqlite-leaf-bundle", "sqlite-pure-fixture")]
from elf import Elf
from replay import cross_check
from scan import scan

FIXTURE = ROOT / "tools/sqlite-pure-fixture/fixture.json"
FIXTURE_SHA256 = "a9df95f55ba2c82be4d83e2c7c6c0844c1d8aa68099db328cde32acb7d41a782"
SOURCE_SHA256 = {
    "sqlite3.c": "0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52",
    "sqlite3.h": "d6c84557261893439b341d2e6c35187ae3ea24fbfd843ad94616f72d89242b8c",
}
PROFILES = {
    "gcc": ("gcc", "deca67950a2b9d1f3811da2018a5abd0eec07986b3b69c08dcd0f83ee6257ae4"),
    "clang": ("clang-19", "9163bc6148a60b948c70ac918a3b8ff0ea6a9f9c4b4cef9b994fd4e65cf149eb"),
}
FLAGS = [
    "-O2", "-m64", "-march=x86-64", "-mtune=generic", "-fPIC", "-fno-builtin",
    "-fno-lto", "-pthread", "-DSQLITE_THREADSAFE=1", "-DSQLITE_OMIT_LOAD_EXTENSION=1",
    "-DSQLITE_MAX_MMAP_SIZE=0", "-DSQLITE_DEFAULT_MMAP_SIZE=0",
]
GETTERS = {
    "sqlite3_stmt_readonly": "stmtReadonly",
    "sqlite3_stmt_isexplain": "stmtIsExplain",
    "sqlite3_stmt_busy": "stmtBusy",
    "sqlite3_bind_parameter_count": "bindParameterCount",
    "sqlite3_value_subtype": "valueSubtype",
    "sqlite3_value_frombind": "valueFromBind",
    "sqlite3_value_nochange": "valueNoChange",
}
FIELD_QUERIES = {"stmtReadonly", "stmtIsExplain", "valueFromBind", "valueNoChange"}
NAMESPACE = "Silmaril.X86.SqliteGetters.Guarded.Stock35401"
MODULE = f"{NAMESPACE}.Thms"
THMS = ROOT / (MODULE.replace(".", "/") + ".lean")
LAYOUT = THMS.with_name("Layout.lean")
RECORDS = HERE / "records.json"
AUDIT = "SqliteGettersBatchEAudit"
LAKE = os.environ.get("LAKE", "lake")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def json_text(value):
    return json.dumps(value, indent=2, sort_keys=True) + "\n"


def open_elf(raw, profile, pin):
    return Elf(raw, {"id": profile, "sha256": pin["sha256"], "kind": "shared"})


def source_returns(source):
    """Recover the full selected definitions and their return expressions."""
    text = (source / "sqlite3.c").read_text()
    evidence = {}
    for symbol in GETTERS:
        signature = rf"^SQLITE_API (?:unsigned )?int {symbol}\([^\n]*\)\{{\n"
        matches = list(re.finditer(signature + r"(.*?)^\}", text, re.M | re.S))
        require(len(matches) == 1, f"ambiguous source definition for {symbol}")
        (match,) = matches
        expr = re.findall(r"^  return (.+);$", match[1], re.M)
        require(len(expr) == 1, f"unexpected return expression for {symbol}")
        evidence[symbol] = {
            "line": text.count("\n", 0, match.start()) + 1,
            "bodySha256": digest(match[0].encode()),
            "returnExpression": expr[0],
        }
    return evidence


def probe_layout(cc, source, probe, out):
    subprocess.run([cc, *FLAGS, "-I", source, "-ffunction-sections", "-fdata-sections",
                    "-Wl,--gc-sections", probe, "-o", out, "-lm"], check=True)
    lines = subprocess.check_output([out], text=True).splitlines()
    return {name: int(value) for name, value in (line.split("=") for line in lines)}


def row_reads(query, cc, layout):
    def read(offset, width, when="always", field=None):
        return {"base": "rdi", "offset": offset, "width": width, "when": when, "field": field}

    if query in ("stmtReadonly", "stmtIsExplain"):
        loads = [read(layout["stmtBitsOffset"], 1 if cc == "gcc" else 4, "non-null",
                      "Vdbe.readOnly" if query == "stmtReadonly" else "Vdbe.explain")]
    elif query == "stmtBusy":
        loads = [read(layout["stmtStateOffset"], 1, "non-null", "Vdbe.eVdbeState")]
    elif query == "bindParameterCount":
        loads = [read(layout["bindCountOffset"], 2, "non-null", "Vdbe.nVar")]
    elif query == "valueSubtype":
        loads = [read(layout["flagsOffset"] + 1, 1, field="high byte of Mem.flags"),
                 read(layout["subtypeOffset"], 1, "MEM_Subtype set", "Mem.eSubtype")]
    else:
        width = (1 if query == "valueFromBind" else 2) if cc == "gcc" else 4
        fields = {1: "low byte of Mem.flags", 2: "Mem.flags", 4: "Mem.flags, enc, eSubtype"}
        loads = [read(layout["flagsOffset"], width, field=fields[width])]
    return [*loads, {"base": "rsp", "offset": 0, "width": 8, "when": "always", "field": "return slot"}]


def collect(build, llvm):
    fixture_data = FIXTURE.read_bytes()
    require(digest(fixture_data) == FIXTURE_SHA256, "fixture digest mismatch")
    pins = json.loads(fixture_data)["profiles"]
    source = build / "3.54.1/source"
    for name, expected in SOURCE_SHA256.items():
        require(digest((source / name).read_bytes()) == expected, f"{name}: source digest mismatch")
    returns = source_returns(source)
    profiles, rows, layouts = {}, [], {}
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=2) as pool:
        # Each compiler reads the same pinned sources and writes its own probe.
        probes = {cc: pool.submit(probe_layout, driver, source, HERE / "layout.c", Path(tmp) / cc)
                  for cc, (driver, _) in PROFILES.items()}
        for cc, (driver, macro_pin) in PROFILES.items():
            key = f"matrix-3.54.1-{cc}"
            pin = pins[key]
            path = build / pin["path"]
            elf = open_elf(path.read_bytes(), key, pin)
            macros = path.with_name("macros.txt").read_bytes()
            require(digest(macros) == macro_pin, f"{key}: macro profile digest mismatch")
            definitions = {row.split()[1]: row.split(maxsplit=2)[-1]
                           for row in macros.decode().splitlines() if row.startswith("#define ")}
            absent = ("SQLITE_ENABLE_API_ARMOR", "SQLITE_DEBUG")
            defined = {"NDEBUG": "1", "SQLITE_VERSION_NUMBER": "3054001",
                       "SQLITE_THREADSAFE": "1", "SQLITE_MAX_VARIABLE_NUMBER": "32766"}
            require(all(name not in definitions for name in absent) and
                    all(definitions.get(name) == value for name, value in defined.items()),
                    f"{key}: incorrect stock macro profile")
            layout = probes[cc].result()
            layouts[cc] = layout
            profiles[key] = {"path": pin["path"], "elfSha256": pin["sha256"], "macrosSha256": macro_pin,
                             "absentMacros": list(absent), "definedMacros": defined, "layout": layout}
            symbols = elf.symbols(GETTERS)
            census = scan(path, GETTERS)["symbols"]
            for symbol, query in GETTERS.items():
                matches = [entry for entry in census if entry["name"] == symbol]
                require(len(matches) == 1 and symbol in symbols, f"{key}: ambiguous or missing {symbol}")
                (entry,) = matches
                extent = symbols[symbol]["extent"]
                raw = bytes(symbols[symbol]["bytes"])
                require(entry["binding"] == "GLOBAL" and entry["visibility"] == "DEFAULT" and
                        extent["address"] == entry["address"] and extent["size"] == entry["size"] and
                        extent["fileOffset"] == entry["file_offset"] and
                        extent["symbolIndex"] == entry["index"] and raw.hex() == entry["body_hex"] and
                        not symbols[symbol]["hasRelocation"] and "decode" in entry,
                        f"{key}: unbound or non-contiguous extent for {symbol}")
                cross_check(path, entry, llvm)
                reads = row_reads(query, cc, layout)
                rows.append({
                    "profile": key, "symbol": symbol, "abi": "sysv64", "entryOffset": 0,
                    "extent": extent, "bodyHex": raw.hex(), "bodySha256": digest(raw),
                    "instructions": entry["decode"], "censusCategory": entry["category"],
                    "query": query, "fieldReadBound": len(reads) - 1, "reads": reads,
                    "theorem": f"{NAMESPACE}.{cc}_{symbol}",
                    "pairedTheorem": f"{NAMESPACE}.{query}_both",
                })
    require(layouts["gcc"] == layouts["clang"], "compiler layout disagreement")
    bodies = {symbol: len({row["bodyHex"] for row in rows if row["symbol"] == symbol})
              for symbol in GETTERS}
    return {"schema": "sqlite-getters-batch-e/v1", "fixturePR": 5510,
            "fixtureSha256": FIXTURE_SHA256, "sourceSha256": SOURCE_SHA256,
            "sourceReturns": returns, "profiles": profiles, "distinctBodies": bodies, "rows": rows}


def short_name(row):
    return row["theorem"].rsplit(".", 1)[-1]


def body_term(address, raw):
    return f"⟨0x{address:x}, [{', '.join(f'0x{byte:02x}' for byte in raw)}]⟩"


def cc_name(row):
    return row["profile"].rsplit("-", 1)[-1]


def render_layout(layout):
    return "\n".join([
        "module", "", "/-! Layout and constants measured by both pinned C compilers. -/", "",
        "@[expose] public section", "", f"namespace {NAMESPACE}.Layout", "",
        *(f"def {name} : Nat := {value}" for name, value in sorted(layout.items())),
        "", f"end {NAMESPACE}.Layout", "",
    ])


def render_thms(rows):
    proof = NAMESPACE.replace("Silmaril.X86", "Silmaril.Proofs.X86")
    lines = [
        "module", "", "public import Silmaril.X86.SqliteGetters.Guarded.Stock35401.Recipes",
        f"public import {NAMESPACE}.Field.Thms",
        f"import {proof}",
        "", "/-! Actual final-ELF extents with kernel-checked recipe gates. -/", "",
        "@[expose] public section", "", f"namespace {NAMESPACE}", "",
    ]
    for row in rows:
        name, cc, query = short_name(row), cc_name(row), row["query"]
        body = body_term(row["extent"]["address"], bytes.fromhex(row["bodyHex"]))
        lines += [f"def {name}_body : Body := {body}", ""]
        if query in FIELD_QUERIES:
            lines += [
                f"theorem {name}_observation : FieldQuery.{query}.Executes .{cc} {name}_body :=",
                f"  {proof}.{query}Executes .{cc} (by decide +kernel)", "",
                f"theorem {name} : Query.{query}.Correct .{cc} {name}_body :=",
                f"  FieldQuery.{query}.correct {name}_observation", "",
            ]
        else:
            lines += [
                f"theorem {name} : Query.{query}.Correct .{cc} {name}_body :=",
                f"  {proof}.{query}Sound .{cc} (by decide +kernel)", "",
            ]
    for symbol, query in GETTERS.items():
        gcc, clang = (f"{cc}_{symbol}" for cc in PROFILES)
        lines += [
            f"theorem {query}_both : Query.{query}.Agree {gcc}_body {clang}_body :=",
            f"  {proof}.agree {gcc} {clang}", "",
        ]
    return "\n".join([*lines, f"end {NAMESPACE}", ""])


def must_reject(action, message):
    try:
        action()
    except ValueError as error:
        if message in str(error):
            return
        raise
    raise ValueError(f"replay accepted invalid input ({message})")


def verify_records(expected, actual):
    require(json_text(expected) == json_text(actual), "strict record mismatch")


def negative_host_checks(actual, build):
    for key, value in (("bodyHex", "c3"), ("profile", "matrix-3.54.1-clang"), ("fieldReadBound", 0)):
        changed = copy.deepcopy(actual)
        changed["rows"][0][key] = value
        must_reject(lambda: verify_records(changed, actual), "record mismatch")

    profiles = actual["profiles"]
    gcc, clang = (profiles[f"matrix-3.54.1-{cc}"] for cc in PROFILES)
    raw = bytearray((build / gcc["path"]).read_bytes())
    raw[actual["rows"][0]["extent"]["fileOffset"]] ^= 1
    pin = {"sha256": gcc["elfSha256"]}
    must_reject(lambda: open_elf(raw, "matrix-3.54.1-gcc", pin), "artifact digest mismatch")
    must_reject(lambda: open_elf((build / clang["path"]).read_bytes(), "matrix-3.54.1-gcc", pin),
                "artifact digest mismatch")

    # A widened ynVar would let MOVSX load the wrong object representation.
    source = build / "3.54.1/source"
    rejected = subprocess.run(["gcc", *FLAGS, "-DSQLITE_MAX_VARIABLE_NUMBER=32767", "-I", source,
                               "-fsyntax-only", HERE / "layout.c"], capture_output=True, text=True)
    require(rejected.returncode != 0 and "signed nVar width" in rejected.stderr,
            "layout probe accepted the wrong signed nVar width")
    print("Rejected changed byte, profile, read bound, swapped ELFs and widened nVar layout", flush=True)


def audit_source(rows):
    lines = [
        "module", "", f"public import {MODULE}", "",
        "open Silmaril.X86 Silmaril.X86.SqliteGetters Silmaril.X86.SqliteGetters.Guarded",
        f"open {NAMESPACE}", "", "public section", "",
    ]
    names = [row["theorem"] for row in rows]
    names.extend(f"{query}_both" for query in GETTERS.values())
    names += ["FieldQuery.result_sound", "FieldQuery.correct"]
    for row in rows:
        name, cc, query = short_name(row), cc_name(row), row["query"]
        bound = row["fieldReadBound"]
        body = bytes.fromhex(row["bodyHex"])
        altered = body_term(row["extent"]["address"], bytes([body[0] ^ 1]) + body[1:])
        gates = [("byte", cc, f"{bound} {altered}"), ("bound", cc, f"{bound - 1} {name}_body")]
        if query in FIELD_QUERIES:
            names.append(f"{name}_observation")
            other = "clang" if cc == "gcc" else "gcc"
            gates.append(("profile", other, f"{bound} {name}_body"))
        for suffix, profile, args in gates:
            test = f"{name}_reject_{suffix}"
            lines += [
                f"theorem {test} : Query.{query}.check .{profile} {args} = false :=",
                "  by decide +kernel", "",
            ]
            names.append(test)
    lines += [
        "theorem narrow_read_insufficient {m : MState} {snapshot : BitVec 32}",
        "    (h : m.memory.readBytes ((m.core.read .rdi).toNat + Layout.flagsOffset) 4 = none) :",
        "    ¬ Query.valueFromBind.Ready m snapshot := by",
        "  intro held",
        "  have backed := held.2.2",
        "  change Ext.HoldsLE m.memory ((m.core.read .rdi).toNat + Layout.flagsOffset) 4 _ at backed",
        "  simp [Ext.HoldsLE, h] at backed", "",
        "theorem subtype_outside {m : MState} {snapshot : BitVec 32}",
        "    (flag : snapshot &&& BitVec.ofNat 32 Layout.subtypeMask ≠ 0)",
        "    (h : 2 ^ 47 < (m.core.read .rdi).toNat + Layout.subtypeOffset + 1) :",
        "    ¬ Query.valueSubtype.Ready m snapshot :=",
        "  fun held => Nat.not_lt_of_ge (held.2 flag).2.1 h", "",
    ]
    for query in GETTERS.values():
        if query not in FIELD_QUERIES:
            continue
        test = f"{query}_missing_wide_span"
        field = f"FieldQuery.{query}"
        guarded = query in ("stmtReadonly", "stmtIsExplain")
        lines += [
            f"theorem {test} {{m : MState}} {{snapshot : BitVec 32}}",
            f"    (narrow : ReadSpan m.memory (m.core.read .rdi) {field}.offset",
            f"      ({field}.readBytes .gcc) (snapshot.setWidth 64))",
            f"    (missing : m.memory.readBytes ((m.core.read .rdi).toNat + {field}.offset) 4 = none) :",
            f"    {field}.Readable .gcc m snapshot ∧",
            f"      ¬ {field}.Readable .clang m snapshot ∧ ¬ Query.{query}.Ready m snapshot := by",
            "  have noWide (wide : ReadSpan m.memory (m.core.read .rdi)",
            f"      {field}.offset 4 (snapshot.setWidth 64)) : False := by",
            "    have backed := wide.2.2",
            "    simp [Ext.HoldsLE, missing] at backed",
        ]
        gcc = "(fun _ => narrow)" if guarded else "narrow"
        wide = "(wide narrow.1)" if guarded else "wide"
        lines += [f"  exact ⟨{gcc}, (fun wide => noWide {wide}), (fun wide => noWide {wide})⟩", ""]
        names.append(test)
    names += ["narrow_read_insufficient", "subtype_outside"]
    lines += [*(f"#print axioms {name}" for name in names), ""]
    return "\n".join(lines), len(names)


def replay_modules(lean, out, modules):
    raw = subprocess.check_output([LAKE, "env", "env", "-0"], cwd=ROOT)
    env = dict(os.fsdecode(entry).split("=", 1) for entry in raw.split(b"\0") if entry)
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(out), env.get("LEAN_PATH"))))
    env["LEAN_NUM_THREADS"] = "1"

    def replay_one(module):
        return subprocess.check_output(
            [*lean, ROOT / "tools/compiler-explorer/Replay.lean"], cwd=ROOT, text=True,
            stderr=subprocess.STDOUT, env=dict(env, SILMARIL_REPLAY_MODULE=module),
        )

    # All inputs are built before this point. Keep a separate kernel process
    # for each module, and emit reports in the original order.
    with ThreadPoolExecutor(max_workers=2) as pool:
        for report in pool.map(replay_one, modules):
            print(report, end="", flush=True)


def kernel_replay(rows, out):
    source = out / f"{AUDIT}.lean"
    audit, count = audit_source(rows)
    source.write_text(audit)
    subprocess.run([LAKE, "build", "--wfail", f"+{MODULE}"], cwd=ROOT, check=True)
    lean = ["lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    axioms = subprocess.check_output(
        [LAKE, "env", *lean, "--root", out, "-o", out / f"{AUDIT}.olean", source], cwd=ROOT, text=True,
        stderr=subprocess.STDOUT,
    )
    (out / "axioms.txt").write_text(axioms)
    reports = re.split(r"\n(?=')", axioms.strip())
    require(len(reports) == count, "incomplete axiom report")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for report in reports:
        if report.endswith("does not depend on any axioms"):
            continue
        match = re.fullmatch(r"'[^']+' depends on axioms: \[([^\]]*)\]", report)
        require(match and {name.strip() for name in match[1].split(",")} <= allowed,
                f"unexpected axioms: {report}")
    path = "Silmaril.X86.SqliteGetters.Guarded"
    proof = "Silmaril.Proofs.X86.SqliteGetters.Guarded"
    replay_modules(lean, out, (
        f"{path}.Defs", proof, f"{path}.Thms", f"{NAMESPACE}.Layout", f"{NAMESPACE}.Defs",
        f"{NAMESPACE}.Field.Defs", f"{proof}.Stock35401.Field", f"{NAMESPACE}.Field.Thms",
        f"{NAMESPACE}.Recipes", f"{proof}.Stock35401", MODULE, AUDIT,
    ))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="directory from sqlite-pure-fixture/replay.py")
    parser.add_argument("out", type=Path, help="new kernel audit output directory")
    parser.add_argument("--llvm", default="llvm-objdump-19")
    args = parser.parse_args()
    build, out = args.build.resolve(), args.out.resolve()
    actual = collect(build, args.llvm)
    verify_records(json.loads(RECORDS.read_text()), actual)
    require(THMS.read_text() == render_thms(actual["rows"]), "Lean bodies disagree with extracted rows")
    require(LAYOUT.read_text() == render_layout(actual["profiles"]["matrix-3.54.1-gcc"]["layout"]),
            "Lean layout disagrees with compiler probes")
    negative_host_checks(actual, build)
    out.mkdir(parents=True)
    kernel_replay(actual["rows"], out)
    (out / "checked-records.json").write_text(json_text(actual))
    print(f"Replayed {len(actual['rows'])} exact linked entries", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(getattr(error, "output", None) or str(error))
