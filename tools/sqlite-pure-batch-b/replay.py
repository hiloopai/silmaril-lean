#!/usr/bin/env python3
"""Strict replay of the two diagnostic ELF receipts and six Batch B proofs."""

import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FIXTURE = HERE.parent / "sqlite-pure-fixture"
BUNDLE = HERE.parent / "sqlite-leaf-bundle"
sys.path[:0] = [str(FIXTURE), str(BUNDLE)]

from elf import Elf
from replay import cross_check
from scan import Instruction, PADDING, instruction_effect, scan

ROOT = HERE.parents[1]
NAMESPACE = "Silmaril.Elf.Corpus.SqliteDiagnosticB"
SLICES = ROOT / "Silmaril/Elf/Corpus/SqliteDiagnosticB/Slices.lean"
AUDIT = "44cd86269f54efd2f34fc014b0ca02d03bee5c31"
PROFILES = ("diagnostic-gcc", "diagnostic-clang")
FUNCTIONS = (
    ("sqlite3AbsInt32", "abs", (0xf1b0, 0x2bfa0), (9, 7)),
    ("sqlite3HexToInt", "hex", (0xf160, 0x48e10), (7, 7)),
    ("walFramePage", "wal", (0x10770, 0x25d60), (4, 5)),
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(*argv, **kwargs):
    return subprocess.run(argv, cwd=ROOT, check=True, text=True, **kwargs)


def load(path):
    def unique_fields(pairs):
        result = dict(pairs)
        if len(result) != len(pairs):
            raise ValueError(f"{path}: duplicate JSON key")
        return result

    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_fields)


def fixture_profiles():
    for name in ("fixture.json", "replay.py", "scan.py"):
        path = f"tools/sqlite-pure-fixture/{name}"
        pinned = subprocess.check_output(["git", "show", f"{AUDIT}:{path}"], cwd=ROOT)
        if pinned != (FIXTURE / name).read_bytes():
            raise ValueError(f"fixture input differs from the audit commit: {path}")
    return load(FIXTURE / "fixture.json")["profiles"]


def meaningful_stream(row):
    """Compare reachable operations and branch destinations by instruction index."""
    start = row["address"]
    body = [i for i in row["decode"] if i["visited"]]
    substantive = [i for i in body if not PADDING.match(i["asm"])]
    stream = []
    for i in substantive:
        insn = Instruction(start + i["offset"], bytes.fromhex(i["bytes"]), i["asm"])
        mnemonic, shape, target = instruction_effect(insn)
        if shape == "branch":
            ordinal = next(j for j, entry in enumerate(substantive)
                           if start + entry["offset"] >= target)
            stream.append(f"{mnemonic} -> instruction {ordinal}")
        else:
            stream.append(i["asm"])
    return stream


def extract(build, llvm):
    pins = fixture_profiles()
    names = [symbol for symbol, *_ in FUNCTIONS] + ["jsonHexToInt"]
    profiles = {}
    for index, profile in enumerate(PROFILES):
        pin = pins[profile]
        path = build / pin["path"]
        artifact = {"id": profile, "sha256": pin["sha256"], "kind": "shared"}
        data = path.read_bytes()
        symbols = Elf(data, artifact).symbols(names)
        census = scan(path, names)
        if census["elf_sha256"] != pin["sha256"]:
            raise ValueError(f"{profile}: census digest disagrees")
        observed = {row["name"]: row for row in census["symbols"] if row["name"] in names}
        if set(symbols) != set(names) or set(observed) != set(names):
            raise ValueError(f"{profile}: missing Batch B symbol")
        rows = {}
        for name in names:
            found = observed[name]
            source = symbols[name]
            extent = source["extent"]
            body = bytes(source["bytes"])
            expected = (found["index"], found["address"], found["file_offset"], found["size"])
            actual = (extent["symbolIndex"], extent["address"], extent["fileOffset"], extent["size"])
            if (actual != expected or source["hasRelocation"] or found["kind"] != "local-exact"
                    or found["category"] not in {"A", "B"} or found["body_hex"] != body.hex()):
                raise ValueError(f"{profile}: ELF body binding disagrees for {name}")
            cross_check(path, found, llvm)
            rows[name] = {"extent": extent, "bodyHex": body.hex(), "hasRelocation": False,
                          "stream": meaningful_stream(found)}

        alias = rows.pop("jsonHexToInt")
        hex_row = rows["sqlite3HexToInt"]
        if alias["bodyHex"] != hex_row["bodyHex"] or alias["stream"] != hex_row["stream"]:
            raise ValueError(f"{profile}: hex alias differs")
        alias["relationship"] = ("same-extent" if alias["extent"]["address"] == hex_row["extent"]["address"]
                                 else "same-body")
        alias["coverage"] = 0
        for name, key, entries, bounds in FUNCTIONS:
            row = rows[name]
            if row["extent"]["address"] != entries[index]:
                raise ValueError(f"{profile}: unexpected entry for {name}")
            row["spec"] = {"abs": "abs32", "hex": "hexDigit", "wal": "framePage"}[key]
            row["maxRetirements"] = bounds[index]
            row["theorem"] = f"{key}{'Gcc' if index == 0 else 'Clang'}"

        profiles[profile] = {"profile": pin, "rows": rows, "jsonHexToIntAlias": alias}
        changed = bytearray(data)
        changed[rows["sqlite3AbsInt32"]["extent"]["fileOffset"]] ^= 1
        reject_digest(changed, artifact)
        other_pin = pins[PROFILES[1 - index]]
        reject_digest(data, {**artifact, "sha256": other_pin["sha256"]})

    for name, *_ in FUNCTIONS:
        if profiles[PROFILES[0]]["rows"][name]["stream"] == profiles[PROFILES[1]]["rows"][name]["stream"]:
            raise ValueError(f"no meaningful instruction difference for {name}")
    return {"schema": 1, "audit": AUDIT, "abi": "SysV AMD64", "profiles": profiles}


def reject_digest(data, artifact):
    try:
        Elf(data, artifact)
    except ValueError as exc:
        if "digest mismatch" not in str(exc):
            raise
    else:
        raise ValueError("altered ELF bytes or a swapped profile were accepted")


def validate(expected, found):
    if json.dumps(expected, sort_keys=True) != json.dumps(found, sort_keys=True):
        raise ValueError("Batch B records differ from the pinned profile or extracted symbol receipts")


def inputs(records):
    lines = ["module", "", "public import Silmaril.Elf.LeafBundle.Defs", "",
             "/-! Exact slices from the Batch B records. Strict replay regenerates this file. -/", "",
             "@[expose] public section", "", f"namespace {NAMESPACE}",
             "open Silmaril.Elf.LeafBundle", ""]
    for id_, data in records["profiles"].items():
        artifact = id_.removeprefix("diagnostic-") + "Artifact"
        lines += [f'def {artifact} : Artifact :=',
                  f'  ⟨"{id_}", "{data["profile"]["sha256"]}", .shared⟩', ""]
        for row in data["rows"].values():
            name = row["theorem"]
            e = row["extent"]
            body = ", ".join(f"0x{byte:02x}" for byte in bytes.fromhex(row["bodyHex"]))
            lines += [
                f'def {name}Slice : Slice :=',
                f'  ⟨⟨{artifact}.sha256, {e["symbolTable"]}, {e["symbolIndex"]}, '
                f'{e["sectionIndex"]}, {e["fileOffset"]:#x}, {e["address"]:#x}, {e["size"]}⟩,',
                f'    [{body}], false⟩',
                f'def {name}Object := {name}Slice.functionObject',
                f'example : {name}Slice.check {artifact} = true := by decide',
                "",
            ]
    return "\n".join(lines) + f"end {NAMESPACE}\n"


def prove(records, out):
    generated = out / "Slices.lean"
    generated.write_text(inputs(records), encoding="utf-8")
    if SLICES.read_bytes() != generated.read_bytes():
        raise ValueError("Lean slices differ from the validated ELF records")

    run("lake", "build", "--wfail", f"+{NAMESPACE}.Thms")
    theorems = [f"{NAMESPACE}.{row['theorem']}"
                for data in records["profiles"].values() for row in data["rows"].values()]
    audit = out / "Audit.lean"
    audit.write_text(f"module\n\nimport {NAMESPACE}.Thms\n\n" +
                     "".join(f"#print axioms {theorem}\n" for theorem in theorems),
                     encoding="utf-8")
    lean = ("lake", "env", "lean", "-DwarningAsError=true")
    compiled = run(*lean, "--root", out, audit, stdout=subprocess.PIPE)
    print(compiled.stdout, end="", flush=True)
    for theorem in theorems:
        match = re.search(rf"'{re.escape(theorem)}' (does not depend on any axioms|"
                          r"depends on axioms: \[([^\]]*)\])", compiled.stdout)
        if not match or (match[2] and {axiom.strip() for axiom in match[2].split(",")} - ALLOWED_AXIOMS):
            raise ValueError(f"missing or disallowed axiom report for {theorem}")

    for module in (f"{NAMESPACE}.Slices", "Silmaril.Proofs.Elf.Corpus.SqliteDiagnosticB",
                   f"{NAMESPACE}.Thms"):
        run(*lean, HERE.parent / "compiler-explorer" / "Replay.lean",
            env={**os.environ, "SILMARIL_REPLAY_MODULE": module})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="build directory from the pinned fixture")
    parser.add_argument("out", type=Path, help="scratch directory for generated Lean inputs")
    parser.add_argument("--llvm", default="llvm-objdump-19")
    args = parser.parse_args()
    expected = load(HERE / "records.json")
    found = extract(args.build.resolve(), args.llvm)
    validate(expected, found)

    altered = deepcopy(found)
    altered["profiles"]["diagnostic-clang"]["profile"]["recipe"] = "Clang -O2"
    try:
        validate(expected, altered)
    except ValueError:
        pass
    else:
        raise ValueError("altered profile was accepted")

    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    prove(found, out)
    print("Batch B: 6 validated diagnostic rows, 3 distinct GCC/Clang pairs, 0 alias coverage")


if __name__ == "__main__":
    main()
