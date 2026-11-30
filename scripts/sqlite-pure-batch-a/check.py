#!/usr/bin/env python3
"""Strictly re-extract and kernel-replay the pinned SQLite batch A symbols."""

import argparse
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
TOOLS = ROOT / "tools"
FIXTURE = TOOLS / "sqlite-pure-fixture"
sys.path[:0] = [str(TOOLS / "sqlite-leaf-bundle"), str(FIXTURE)]

from elf import Elf
from scan import elf_layout

NAMESPACE = "Silmaril.X86.PureLeaf.SqliteBatchA"
MODULES = (f"{NAMESPACE}.Defs", "Silmaril.Proofs.X86.PureLeaf.SqliteBatchA.Sound",
           f"{NAMESPACE}.Thms", f"{NAMESPACE}.Receipts")
LEAN_RECEIPTS = ROOT / (MODULES[-1].replace(".", "/") + ".lean")
LAKE = os.environ.get("LAKE", "lake")
PROFILES = {"diagnostic-gcc": "diagnosticGcc", "diagnostic-clang": "diagnosticClang"}
SYMBOLS = ("walNextHash", "walHash", "pwr10to2", "pwr2to10")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def strict_object(profile, raw, pin):
    return Elf(raw, {"id": profile, "sha256": pin["elf_sha256"], "kind": "shared"})


def verify_profile(profile, raw, pin, rows, snapshot):
    elf = strict_object(profile, raw, pin)
    symbols = elf.symbols(SYMBOLS)
    require(set(symbols) == set(SYMBOLS), f"{profile}: missing batch A symbol")
    snapshot.write_bytes(raw)
    _, _, writes = elf_layout(snapshot)
    for name in SYMBOLS:
        symbol = symbols[name]
        ex = symbol["extent"]
        body = bytes(symbol["bytes"])
        entry, size = ex["address"], ex["size"]
        label = f"{PROFILES[profile]}_{name}"
        row = {
            "profile": profile,
            "symbol": name,
            "abi": "sysv64",
            "symbol_table": ex["symbolTable"],
            "symbol_index": ex["symbolIndex"],
            "section_index": ex["sectionIndex"],
            "entry_va": entry,
            "file_offset": ex["fileOffset"],
            "size": size,
            "body_hex": body.hex(),
            "body_sha256": sha256(body).hexdigest(),
            "lean_theorem": f"{NAMESPACE}.{label}",
        }
        require(entry + size < 2**47, f"{profile} {name}: extent outside lower canonical addresses")
        require(not symbol["hasRelocation"]
                and all(addr + 8 <= entry or entry + size <= addr for addr in writes),
                f"{profile} {name}: executable relocation")
        require(row == rows[profile, name], f"{profile} {name}: exact symbol receipt mismatch")
        yield row


def expect_digest_rejection(profile, raw, pin, opponent):
    try:
        strict_object(profile, raw, pin)
    except ValueError as error:
        require(str(error) == f"{profile}: artifact digest mismatch",
                f"{profile}: {opponent} rejected for unexpected reason: {error}")
    else:
        raise ValueError(f"{profile}: accepted {opponent}")
    print(f"{profile}: rejected {opponent} at the ELF digest gate", flush=True)


def replay_inputs(matrix):
    pins = json.loads((HERE / "receipts.json").read_text())
    require(pins["schema"] == "sqlite-pure-batch-a/v1", "unexpected receipt schema")
    source = pins["source"]
    require(sha256((ROOT / source["path"]).read_bytes()).hexdigest() == source["sha256"],
            "amalgamation source digest mismatch")
    fixture = json.loads((FIXTURE / "fixture.json").read_text())["profiles"]
    require(set(pins["profiles"]) == set(PROFILES), "unexpected batch A profiles")
    rows = {(row["profile"], row["symbol"]): row for row in pins["rows"]}
    expected = {(profile, name) for profile in PROFILES for name in SYMBOLS}
    require(rows.keys() == expected and len(pins["rows"]) == len(expected),
            "expected one receipt per batch A profile and symbol")

    raw = {}
    for profile, pin in pins["profiles"].items():
        original = fixture[profile]
        require((pin["elf_path"], pin["elf_sha256"], source["version"]) ==
                (original["path"], original["sha256"], original["version"]),
                f"{profile}: disagrees with the candidate inventory")
        raw[profile] = (matrix / pin["elf_path"]).read_bytes()

    verified = []
    with tempfile.TemporaryDirectory(prefix="sqlite-pure-batch-a-") as tmp:
        for profile, other in (tuple(PROFILES), tuple(reversed(PROFILES))):
            pin = pins["profiles"][profile]
            snapshot = Path(tmp) / pin["elf_path"].split("/")[-1]
            verified.extend(verify_profile(profile, raw[profile], pin, rows, snapshot))
            print(f"{profile}: verified four exact symbols in {pin['elf_sha256']}", flush=True)

            expect_digest_rejection(profile, raw[other], pin, f"opposed profile {other}")
            changed = bytearray(raw[profile])
            changed[rows[profile, "walNextHash"]["file_offset"] + 2] ^= 1
            expect_digest_rejection(profile, changed, pin, "mutated walNextHash displacement")
    return verified


def render_receipts(rows):
    parts = [f"""module

public import {NAMESPACE}.Thms

/-! Pinned symbol bodies from scripts/sqlite-pure-batch-a/receipts.json.
The batch replay driver independently extracts the ELFs and checks this file. -/

@[expose] public section

namespace {NAMESPACE}
"""]
    for row in rows:
        name = row["symbol"]
        label = row["lean_theorem"].rsplit(".", 1)[1]
        body = ", ".join(f"0x{byte:02x}" for byte in bytes.fromhex(row["body_hex"]))
        parts.append(f"""
def {label}Object : FunctionObject :=
  ⟨⟨0x{row["entry_va"]:x}, [{body}]⟩, 0, .sysv64, []⟩

theorem {label} : Correct {label}Object .{name} :=
  check_sound (by decide +kernel)
""")
    parts.append("""
-- The sibling exponent body has the same length and a different factor and shift.
example : check diagnosticGcc_pwr2to10Object .pwr10to2 = false := by decide +kernel

-- A decodable but incorrect displacement, an extra byte, and opposed ABI metadata.
example :
    check { diagnosticGcc_walNextHashObject with region :=
      ⟨0x10760, [0x8d, 0x47, 0x00, 0x25, 0xff, 0x1f, 0x00, 0x00, 0xc3]⟩ }
      .walNextHash = false := by decide +kernel

example :
    check { diagnosticGcc_walNextHashObject with region :=
      { diagnosticGcc_walNextHashObject.region with
        bytes := diagnosticGcc_walNextHashObject.region.bytes ++ [0x90] } }
      .walNextHash = false := by decide +kernel

example : check { diagnosticGcc_walNextHashObject with abi := .ms64 }
    .walNextHash = false := by decide +kernel

example : check { diagnosticGcc_walNextHashObject with entryOffset := 1 }
    .walNextHash = false := by decide +kernel

example : check { diagnosticGcc_walNextHashObject with relocationOffsets := [3] }
    .walNextHash = false := by decide +kernel

end Silmaril.X86.PureLeaf.SqliteBatchA
""")
    return "".join(parts)


def lean_replay(rows):
    subprocess.run([LAKE, "build", "--wfail", f"+{MODULES[-1]}"], cwd=ROOT, check=True)
    for module in MODULES:
        env = dict(os.environ, SILMARIL_REPLAY_MODULE=module)
        subprocess.run([LAKE, "env", "lean", "-DwarningAsError=true",
                        "tools/compiler-explorer/Replay.lean"], cwd=ROOT, env=env, check=True)

    names = [row["lean_theorem"] for row in rows]
    audit = f"import {MODULES[-1]}\n" + "".join(f"#print axioms {name}\n" for name in names)
    result = subprocess.run([LAKE, "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT, input=audit, text=True, stdout=subprocess.PIPE, check=True)
    print(result.stdout, end="", flush=True)
    for name in names:
        match = re.search(rf"^'{re.escape(name)}' (?:does not depend on any axioms|"
                          r"depends on axioms: \[([^\]]*)\])$", result.stdout, re.M)
        require(match is not None, f"missing axiom report for {name}")
        axioms = {value.strip() for value in (match[1] or "").split(",") if value.strip()}
        require(axioms <= ALLOWED_AXIOMS, f"{name}: unexpected axioms {axioms - ALLOWED_AXIOMS}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--matrix-dir", required=True, type=Path,
                        help="fixture build directory containing the two diagnostic ELFs")
    args = parser.parse_args()
    rows = replay_inputs(args.matrix_dir)
    require(LEAN_RECEIPTS.read_text() == render_receipts(rows),
            "re-extracted bodies disagree with the checked Lean receipts")
    lean_replay(rows)
    print(f"SQLite batch A: {len(rows)} exact ELF receipts replayed", flush=True)


if __name__ == "__main__":
    main()
