#!/usr/bin/env python3
"""Strict replay of Batch B image validations and shared downstream proofs."""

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
PAIR_PROOFS = {
    "sqlite3AbsInt32": {"evaluator": "absEval", "spec": "abs32", "downstreamTheorem": "absEval_sound"},
    "sqlite3HexToInt": {"evaluator": "hexEval", "spec": "hexDigit", "downstreamTheorem": "hexEval_sound",
                        "domain": "isHex"},
    "walFramePage": {"evaluator": "walEval", "spec": "framePage", "downstreamTheorem": "walEval_sound"},
}
C_SOURCE = "Silmaril.Compiler.C.PureSpec.Sqlite"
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
            row["spec"] = PAIR_PROOFS[name]["spec"]
            row["maxRetirements"] = bounds[index]
            row["theorem"] = f"{key}{'Gcc' if index == 0 else 'Clang'}"
            row["validation"] = row["theorem"] + "_validates"

        profiles[profile] = {"profile": pin, "rows": rows, "jsonHexToIntAlias": alias}
        changed = bytearray(data)
        changed[rows["sqlite3AbsInt32"]["extent"]["fileOffset"]] ^= 1
        reject_digest(changed, artifact)
        other_pin = pins[PROFILES[1 - index]]
        reject_digest(data, {**artifact, "sha256": other_pin["sha256"]})

    for name, *_ in FUNCTIONS:
        if profiles[PROFILES[0]]["rows"][name]["stream"] == profiles[PROFILES[1]]["rows"][name]["stream"]:
            raise ValueError(f"no meaningful instruction difference for {name}")
    return {"schema": 1, "audit": AUDIT, "abi": "SysV AMD64", "profiles": profiles, "pairs": PAIR_PROOFS}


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


def audit_source(records, check_c_abs):
    lines = ["module", "", f"public import {NAMESPACE}.Thms"]
    if check_c_abs:
        lines.append(f"public import {C_SOURCE}.Thms")
    lines += ["", "namespace SqliteBatchBAudit", f"open {NAMESPACE}", ""]
    theorems = []
    for pair in records["pairs"].values():
        proof = pair["downstreamTheorem"]
        domain = pair.get("domain")
        binder = f" (h : {domain} x)" if domain else ""
        arg = " h" if domain else ""
        lines += [f"example (x : BitVec 32){binder} : {pair['evaluator']} x = {pair['spec']} x :=",
                  f"  {proof} x{arg}", ""]
        theorems.append(f"{NAMESPACE}.{proof}")
    for artifact in records["profiles"].values():
        for symbol, row in artifact["rows"].items():
            pair = records["pairs"][symbol]
            theorem, validation = row["theorem"], row["validation"]
            source = f"{theorem}Object"
            bound = row["maxRetirements"]
            domain = pair.get("domain", "(fun _ => True)")
            lines += [
                f"example : Correct {source} (fun _ => True) {pair['evaluator']} {bound} := {validation}",
                f"example : Correct {source} {domain} {pair['spec']} {bound} := {theorem}",
                "",
            ]
            theorems.extend(f"{NAMESPACE}.{name}" for name in (validation, theorem))

    if check_c_abs:
        lines.append(f"""public theorem absGeneratedBody (x : BitVec 32) :
    ({C_SOURCE}.sqlite3AbsInt32Body.run [x.toInt]).map (BitVec.ofInt 32) =
      .ok (absEval x) := by
  have domain : {C_SOURCE}.sqlite3AbsInt32Contract.domain [x.toInt] := by
    change decide (-2147483648 ≤ x.toInt ∧ x.toInt < 2147483648) = true ∧ True
    exact ⟨decide_eq_true ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩, trivial⟩
  have value : {C_SOURCE}.sqlite3AbsInt32Body.run [x.toInt] =
      .ok ({C_SOURCE}.sqlite3AbsInt32Contract.result [x.toInt]) :=
    {C_SOURCE}.abs_checked.evaluates _ domain
  exact (congrArg (Except.map (BitVec.ofInt 32)) value).trans
    (congrArg Except.ok (absEval_sound x).symm)

""")
        theorems.append("SqliteBatchBAudit.absGeneratedBody")
    lines += ["end SqliteBatchBAudit", ""]
    lines.extend(f"#print axioms {theorem}" for theorem in theorems)
    return "\n".join(lines) + "\n", theorems


def prove(records, out, check_c_abs):
    generated = out / "Slices.lean"
    generated.write_text(inputs(records), encoding="utf-8")
    if SLICES.read_bytes() != generated.read_bytes():
        raise ValueError("Lean slices differ from the validated ELF records")

    targets = [f"+{NAMESPACE}.Thms"]
    if check_c_abs:
        targets.append(f"+{C_SOURCE}.Thms")
    run("lake", "build", "--wfail", *targets)
    source, theorems = audit_source(records, check_c_abs)
    audit = out / "Audit.lean"
    audit.write_text(source, encoding="utf-8")
    lean = ("lake", "env", "lean", "-DwarningAsError=true")
    compiled = subprocess.run(
        [*lean, "--root", out, "-o", out / "Audit.olean", audit],
        cwd=ROOT, text=True, stdout=subprocess.PIPE,
    )
    print(compiled.stdout, end="", flush=True)
    compiled.check_returncode()
    for theorem in theorems:
        match = re.search(rf"'{re.escape(theorem)}' (does not depend on any axioms|"
                          r"depends on axioms: \[([^\]]*)\])", compiled.stdout)
        if not match or (match[2] and {axiom.strip() for axiom in match[2].split(",")} - ALLOWED_AXIOMS):
            raise ValueError(f"missing or disallowed axiom report for {theorem}")

    proof_module = "Silmaril.Proofs.Elf.Corpus.SqliteDiagnosticB"
    env = {**os.environ,
           "LEAN_PATH": os.pathsep.join(filter(None, [str(out), os.getenv("LEAN_PATH")]))}
    for module in (f"{NAMESPACE}.Slices", proof_module, f"{proof_module}.Downstream",
                   f"{NAMESPACE}.Thms", "Audit"):
        run(*lean, HERE.parent / "compiler-explorer" / "Replay.lean",
            env={**env, "SILMARIL_REPLAY_MODULE": module})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="build directory from the pinned fixture")
    parser.add_argument("out", type=Path, help="scratch directory for generated Lean inputs")
    parser.add_argument("--llvm", default="llvm-objdump-19")
    parser.add_argument("--check-c-abs", action="store_true",
                        help="also replay the bridge to the generated C Abs body")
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
    prove(found, out, args.check_c_abs)
    print("Batch B: 6 validated diagnostic rows, 3 shared downstream proofs, 0 alias coverage")


if __name__ == "__main__":
    main()
