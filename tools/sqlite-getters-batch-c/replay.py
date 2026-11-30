#!/usr/bin/env python3
"""Recheck batch C ELF receipts and replay their shared Lean contracts."""

import argparse
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / "tools" / tool) for tool in ("sqlite-leaf-bundle", "sqlite-pure-fixture")]
from elf import Elf
from scan import JCC, PADDING, run as binutils, scan

AUDIT_MAIN = "44cd86269f54efd2f34fc014b0ca02d03bee5c31"
FIXTURE = ROOT / "tools/sqlite-pure-fixture/fixture.json"
FIXTURE_SHA256 = "a9df95f55ba2c82be4d83e2c7c6c0844c1d8aa68099db328cde32acb7d41a782"
HEADER = ROOT / "corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.h"
SYMBOLS = {
    "sqlite3_db_handle": "dbHandle",
    "sqlite3_str_errcode": "strErrcode",
    "sqlite3PagerBackupPtr": "pagerBackupPtr",
    "sqlite3_sourceid": "sourceId",
    "sqlite3_libversion": "libversion",
}
GUARDS = {"dbHandle", "strErrcode"}
ENTRIES = {
    "matrix-3.54.1-gcc": {
        "sqlite3_db_handle": 0x27450, "sqlite3_str_errcode": 0x25bd0, "sqlite3PagerBackupPtr": None,
        "sqlite3_sourceid": 0x29450, "sqlite3_libversion": 0x280a0,
    },
    "matrix-3.54.1-clang": {
        "sqlite3_db_handle": 0x1aad0, "sqlite3_str_errcode": 0x11090, "sqlite3PagerBackupPtr": None,
        "sqlite3_sourceid": 0x2a800, "sqlite3_libversion": 0x21b40,
    },
    "diagnostic-gcc": {"sqlite3PagerBackupPtr": 0x105b0},
    "diagnostic-clang": {"sqlite3PagerBackupPtr": 0x12b20},
}
LLVM_LINE = re.compile(r"^\s*([\da-f]+):\s+((?:[\da-f]{2}[ \t]+)+)\S")
RIP_OPERAND = re.compile(r"\[rip[+-]0x[\da-f]+\]")
MODULE = "SqliteGettersBatchC"
LAKE = os.environ.get("LAKE", "lake")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def json_text(value):
    return json.dumps(value, indent=2, sort_keys=True) + "\n"


def checked_elf(raw, profile, pin):
    return Elf(raw, {"id": profile, "sha256": pin["sha256"], "kind": "shared"})


def nearby_writes(writes, address, size):
    return [(start, fields) for start, fields in writes if start < address + size and address < start + 8]


def dynamic_writes(path):
    # scan() independently checks the complete dynamic RELA inventory and its 8-byte types.
    return [(int(fields[0], 16), fields[1:])
            for line in binutils("readelf", "-WrD", path).splitlines()
            if len(fields := line.split()) >= 3 and fields[2].startswith("R_X86_64_")]


def readonly_string(elf, writes, address, data):
    segment, offset = elf.linked_offset(address, len(data))
    require(segment.flags == 4, "expected a read-only PT_LOAD string")
    require(not nearby_writes(writes, address, len(data)), "dynamic relocation overlaps string")
    require(elf.span(offset, len(data)) == data, "image string bytes mismatch")
    return {"address": address, "fileOffset": offset, "bytesHex": data.hex()}


def slot_binding(elf, path, writes, slot, version):
    match = nearby_writes(writes, slot, 8)
    require(len(match) == 1 and match[0][0] == slot, "expected one exact GOT relocation")
    _, fields = match[0]
    require(len(fields) == 6 and fields[1] == "R_X86_64_GLOB_DAT" and
            fields[3:] == ["sqlite3_version", "+", "0"], "unexpected GOT linkage")
    info, address = int(fields[0], 16), int(fields[2], 16)
    index = info >> 32
    require(info & 0xffffffff == 6 and index != 0, "unexpected relocation info")
    expected = [f"{index}:", f"{address:016x}", str(len(version)), "OBJECT", "GLOBAL", "DEFAULT"]
    symbols = [line.split() for line in binutils("readelf", "-WsD", path).splitlines()]
    definitions = [row for row in symbols if row and row[-1] == "sqlite3_version"]
    require(len(definitions) == 1 and definitions[0][:6] == expected and definitions[0][6].isdigit(),
            "expected a defined GLOBAL DEFAULT sqlite3_version in the dynamic symbol table")
    segment, offset = elf.linked_offset(slot, 8)
    require(segment.flags == 6 and slot % 8 == 0, "expected an aligned GOT slot in a writable PT_LOAD")
    require(any(s.kind == 0x6474e552 and s.address <= slot and slot + 8 <= s.address + s.memory_size
                for s in elf.segments), "GOT slot falls outside PT_GNU_RELRO")
    return {
        "slotAddress": slot,
        "slotFileOffset": offset,
        "slotFileBytesHex": elf.span(offset, 8).hex(),
        "relocation": {"type": "R_X86_64_GLOB_DAT", "typeNumber": 6, "addend": 0,
                       "symbol": "sqlite3_version", "symbolIndex": index,
                       "sectionIndex": int(definitions[0][6]), "resolution": "this-image"},
        "string": readonly_string(elf, writes, address, version),
    }


def offset_target(entry, body):
    require(len(body) == 8 and body[-1] == 0xc3, "unexpected RIP-relative body extent")
    return entry + 7 + int.from_bytes(body[3:7], "little", signed=True)


def stream(row):
    """Keep operands and branch destinations while ignoring padding and layout displacements."""
    instructions = [i for i in row["decode"] if not PADDING.match(i["asm"])]
    positions = {row["address"] + i["offset"]: index for index, i in enumerate(instructions)}
    ops = []
    for insn in instructions:
        mnemonic, _, operand = insn["asm"].partition(" ")
        if mnemonic in JCC:
            target = int(operand.split()[0], 16)
            ops.append(f"{mnemonic} instruction {positions[target]}")
        else:
            ops.append(RIP_OPERAND.sub("[rip+image-displacement]", insn["asm"]))
    return ops


def llvm_agrees(path, row, llvm):
    start = row["address"]
    result = binutils(llvm, "-dz", "--x86-asm-syntax=intel", f"--start-address={start}",
                      f"--stop-address={start + row['size']}", path)
    decoded = {int(match[1], 16) - start: bytes.fromhex(match[2]).hex()
               for line in result.splitlines() if (match := LLVM_LINE.match(line))}
    require(decoded == {i["offset"]: i["bytes"] for i in row["decode"]},
            f"{path}: LLVM boundary mismatch for {row['name']}")


def c_string(header, macro):
    value = re.search(rf'^#define {macro}\s+"([^"]+)"$', header, re.M)
    require(value is not None, f"missing {macro}")
    return value[1].encode("ascii") + b"\0"


def collect(build, llvm):
    fixture = FIXTURE.read_bytes()
    require(sha256(fixture).hexdigest() == FIXTURE_SHA256, "audit fixture profile digest mismatch")
    profiles = json.loads(fixture)["profiles"]
    header = HEADER.read_text()
    source_id, version = (c_string(header, name) for name in ("SQLITE_SOURCE_ID", "SQLITE_VERSION"))
    rows = []
    audit = {}
    for profile, pin in profiles.items():
        path = (ROOT if pin["vendored"] else build) / pin["path"]
        elf = checked_elf(path.read_bytes(), profile, pin)
        census = scan(path, SYMBOLS)
        candidates = {name: [r for r in census["symbols"] if r["name"] == name] for name in SYMBOLS}
        audit[profile] = {}
        for name, matches in candidates.items():
            require(len(matches) <= 1, f"{profile}: ambiguous {name}")
            audit[profile][name] = stream(matches[0]) if matches else None
        if profile not in ENTRIES:
            continue
        observed = elf.symbols(ENTRIES[profile])
        writes = dynamic_writes(path)
        for name, entry in ENTRIES[profile].items():
            if entry is None:
                require(not candidates[name] and name not in observed, f"{profile}: unexpected {name}")
                continue
            require(len(candidates[name]) == 1 and name in observed, f"{profile}: missing {name}")
            (candidate,) = candidates[name]
            llvm_agrees(path, candidate, llvm)
            extent = observed[name]["extent"]
            body = bytes(observed[name]["bytes"])
            require(extent["address"] == entry and extent["fileOffset"] == candidate["file_offset"] and
                    extent["symbolIndex"] == candidate["index"] and body.hex() == candidate["body_hex"] and
                    not observed[name]["hasRelocation"] and not nearby_writes(writes, entry, len(body)),
                    f"{profile}: unexpected {name} symbol extent or relocation")
            contract = SYMBOLS[name]
            row = {"profile": profile, "symbol": name, "abi": "sysv64", "entryOffset": 0,
                   "extent": extent, "bodyHex": body.hex(), "bodySha256": sha256(body).hexdigest(),
                   "contract": contract, "instructionStream": audit[profile][name],
                   "theorem": label(profile, name)}
            if contract in GUARDS:
                require(candidate["binding"] == "GLOBAL" and candidate["visibility"] == "DEFAULT",
                        f"{name}: unexpected public entry binding")
            elif contract == "pagerBackupPtr":
                require(candidate["binding"] == "LOCAL" and candidate["visibility"] == "DEFAULT",
                        "expected the retained internal getter")
            elif contract == "sourceId":
                row["image"] = readonly_string(elf, writes, offset_target(entry, body), source_id)
            else:
                row["image"] = slot_binding(elf, path, writes, offset_target(entry, body), version)
            rows.append(row)
    counts = {name: len({tuple(row["instructionStream"]) for row in rows if row["symbol"] == name})
              for name in SYMBOLS}
    return {"schema": "sqlite-getters-batch-c/v1", "auditMain": AUDIT_MAIN, "auditPR": 5510,
            "distinctStreams": counts, "crossBinaryReuseCredit": sum(n > 1 for n in counts.values()),
            "rows": rows}, audit


def label(profile, symbol):
    return re.sub(r"[.-]", "_", profile) + "_" + symbol


def lean_bytes(raw):
    return "[" + ", ".join(map(str, raw)) + "]"


def render(row):
    name = row["theorem"]
    obj = f"{name}_body"
    body = bytes.fromhex(row["bodyHex"])
    start = f"@[expose] def {obj} : Body := ⟨{row['extent']['address']}, {lean_bytes(body)}⟩\n"
    kind = row["contract"]
    at = "⟨by decide +kernel, by decide +kernel⟩"
    if kind in GUARDS:
        rel = int.from_bytes(body[4:5], "little", signed=True)
        proof = (f"theorem {name} : GuardCorrect .{kind} {obj} :=\n"
                 f"  guard_sound (rel := {body[4]}) (nullOffset := {5 + rel})\n"
                 f"    ⟨{at},\n     {at}, by decide +kernel,\n"
                 f"     {at}, {at},\n     {at}, {at}⟩\n")
    elif kind == "pagerBackupPtr":
        proof = (f"theorem {name} : PagerCorrect 112 {obj} :=\n"
                 f"  pager_sound (disp := 112) {at} {at} (by decide +kernel)\n")
    else:
        image = row["image"]
        data = image if kind == "sourceId" else image["string"]
        data_expr = f"{data['address']} {lean_bytes(bytes.fromhex(data['bytesHex']))}"
        disp = int.from_bytes(body[3:7], "little")
        if kind == "sourceId":
            contract = f"SourceIdCorrect {data_expr}"
            lemma = "sourceid_sound"
        else:
            contract = f"LibversionCorrect {image['slotAddress']} {data_expr}"
            lemma = "libversion_sound"
        proof = (f"theorem {name} : {contract} {obj} :=\n"
                 f"  {lemma} (disp := {disp}) {at} {at} (by decide +kernel)\n")
    return start + proof + f"#print axioms {name}\n"


def verify_records(records, actual):
    require(json_text(records) == json_text(actual), "strict batch C record mismatch")


def must_reject(check, reason):
    try:
        check()
    except ValueError as error:
        if reason in str(error):
            return
        raise
    raise ValueError(f"strict replay accepted invalid input: {reason}")


def negative_cases(actual, build):
    for key, value in (("bodyHex", "c3"), ("profile", "matrix-3.54.1-clang")):
        altered = deepcopy(actual)
        altered["rows"][0][key] = value
        must_reject(lambda: verify_records(altered, actual), "record mismatch")
    altered = deepcopy(actual)
    libversion = next(row for row in altered["rows"] if row["contract"] == "libversion")
    libversion["image"]["relocation"]["addend"] = 1
    must_reject(lambda: verify_records(altered, actual), "record mismatch")
    profiles = json.loads(FIXTURE.read_text())["profiles"]
    gcc, clang = (profiles[f"matrix-3.54.1-{cc}"] for cc in ("gcc", "clang"))
    raw = bytearray((build / gcc["path"]).read_bytes())
    raw[actual["rows"][0]["extent"]["fileOffset"]] ^= 1
    must_reject(lambda: checked_elf(raw, "matrix-3.54.1-gcc", gcc), "artifact digest mismatch")
    must_reject(lambda: checked_elf((build / clang["path"]).read_bytes(), "matrix-3.54.1-gcc", gcc),
                "artifact digest mismatch")
    print("Rejected altered receipt bytes/profile/relocation and altered or swapped ELF input", flush=True)


def lean(*args, env=None, capture=False):
    return subprocess.run([LAKE, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", *args],
                          cwd=ROOT, env=env, text=True, check=True, capture_output=capture)


def kernel_replay(rows, out):
    header = "module\n\npublic import Silmaril.X86.SqliteGetters.Thms\n\nopen Silmaril.X86.SqliteGetters\n\npublic section\n"
    source = out / f"{MODULE}.lean"
    source.write_text(header + "\n".join(render(row) for row in rows))
    subprocess.run([LAKE, "build", "--wfail", "+Silmaril.X86.SqliteGetters.Thms"], cwd=ROOT, check=True)
    log = lean("--root", out, "-o", out / f"{MODULE}.olean", source, capture=True)
    print(log.stdout, end="", flush=True)
    require(len(log.stdout.splitlines()) == len(rows), "incomplete axiom report")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for line in log.stdout.splitlines():
        if line.endswith("does not depend on any axioms"):
            continue
        axioms = re.search(r"depends on axioms: \[(.*)\]$", line)
        require(axioms and set(axioms[1].split(", ")) <= allowed, f"unexpected axioms: {line}")
    lake_env = subprocess.check_output([LAKE, "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), lake_env]))
    for module in ("Silmaril.X86.SqliteGetters.Defs", "Silmaril.Proofs.X86.SqliteGetters.Sound",
                   "Silmaril.X86.SqliteGetters.Thms", MODULE):
        lean(ROOT / "tools/compiler-explorer/Replay.lean", env=dict(env, SILMARIL_REPLAY_MODULE=module))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="full build directory from sqlite-pure-fixture/replay.py")
    parser.add_argument("out", type=Path, help="new directory for replay outputs")
    parser.add_argument("--records", type=Path, default=HERE / "records.json")
    parser.add_argument("--llvm", default="llvm-objdump-19", help="LLVM instruction boundary cross-checker")
    args = parser.parse_args()
    build, out = args.build.resolve(), args.out.resolve()
    actual, audit = collect(build, args.llvm)
    verify_records(json.loads(args.records.read_text()), actual)
    negative_cases(actual, build)
    out.mkdir(parents=True)
    (out / "streams.json").write_text(json_text(audit))
    kernel_replay(actual["rows"], out)
    (out / "checked-records.json").write_text(json_text(actual))
    print(f"Replayed {len(actual['rows'])} exact ELF rows")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(getattr(error, "stdout", None) or str(error))
