#!/usr/bin/env python3
"""Emit DASL v1 for the SQLite leaf bundle and replay it against the pinned ELFs."""

import argparse
from collections import Counter
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

TOOLS = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("sqlite_leaf_bundle", TOOLS / "check.py")
bundle = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bundle)
pure = bundle.pure

TARGET = "+Silmaril.Elf.LeafBundle.Dasl.Thms"
MODULE = "SqliteLeafBundleDaslReplay"
TARGET_REPRESENTATION = {"straight": "register-straight/v1", "cfg": "register-acyclic/v1",
           "buffer": "buffer-recipe/v1"}


def build_object(path):
    corpus = bundle.ROOT / "corpus/sqlite"
    subprocess.run(["sha256sum", "-c", "upstream.sha256"], cwd=corpus, check=True)
    subprocess.run(
        [os.environ.get("CC", "gcc"), "-O2", "-fno-inline", "-ffunction-sections",
         "-fdata-sections", "-fPIC", "-m64", "-march=x86-64", "-mtune=generic",
         "-DSQLITE_THREADSAFE=1", "-DSQLITE_OMIT_LOAD_EXTENSION=1",
         "-DSQLITE_MAX_MMAP_SIZE=0", "-DSQLITE_DEFAULT_MMAP_SIZE=0",
         "-c", "sqlite3.c", "-o", path],
        cwd=corpus / "upstream/sqlite-amalgamation-3540100",
        env=dict(os.environ, LC_ALL="C", SOURCE_DATE_EPOCH="0"), check=True,
    )


def fresh_inventory(plan, artifacts, scratch):
    inventory = bundle.extract(plan, artifacts)
    # Reject a changed file even when the extent and code for each row still match.
    changed = scratch / "changed.elf"
    original = (bundle.ROOT / artifacts[0]["path"]).read_bytes()
    changed.write_bytes(original + b"\0")
    try:
        bundle.extract(plan, [{**artifacts[0], "path": changed}])
    except ValueError as error:
        if "artifact digest mismatch" not in str(error):
            raise
    else:
        raise ValueError("a changed artifact passed its exact pin")
    return inventory


def proposal_source(plan, inventory, candidate, *, emitter=False):
    header = bundle.HEADER
    import_line = "public import Silmaril.Elf.LeafBundle.Thms"
    if emitter:
        header = header.replace(import_line, "public meta import Silmaril.Elf.LeafBundle.Dasl.Defs")
        header = header.replace("@[expose] public section", "public meta section")
    else:
        header = header.replace(import_line, import_line + "\n"
            "public import Silmaril.Elf.LeafBundle.Dasl.Thms\n"
            "public import Silmaril.Formats.Dasl.TranslationRecord.Tactic\n"
            "public import Silmaril.Data.IncludeBytes\n"
            "public import Silmaril.Semantics.TranslationCeiling.Defs")
    return bundle.render_inputs(plan, inventory, candidate).replace(bundle.HEADER, header) + """
open Silmaril.Elf.LeafBundle.Dasl
open Silmaril.Formats.Dasl

"""


def emit(plan, inventory, candidate, out, scratch):
    path = scratch / "Emit.lean"
    source = proposal_source(plan, inventory, candidate, emitter=True)
    records = bundle.lean_list(f"record bundle.name build{i}" for i in range(len(inventory)))
    path.write_text(source + f"""
def records : List TranslationRecord.Record := {records}

end SqliteLeafBundleReplay

def main (args : List String) : IO Unit := do
  let [dest] := args | throw (IO.userError "expected output directory")
  for (r, index) in SqliteLeafBundleReplay.records.zipIdx do
    let some bytes := Silmaril.Formats.Dasl.TranslationRecord.wireEncode? r
      | throw (IO.userError "DASL encoding failed")
    IO.FS.writeBinFile (System.FilePath.mk dest / s!"{{index}}.dasl") bytes
""", encoding="utf-8")
    pure.lean("--run", path, out)


def replay_source(source, plan, artifacts, inventory):
    checks = (TOOLS / "DaslChecks.lean.inc").read_text(encoding="utf-8")
    prelude, regressions = checks.split("\n-- BEGIN REGRESSIONS\n", 1)
    pieces = [source, prelude, """
theorem checkedBundle : bundle.check plan inventory = true := by decide +kernel
theorem bundleSyntax : bundle.Valid plan inventory :=
  Silmaril.Elf.LeafBundle.Bundle.check_sound checkedBundle
"""]
    for i, (artifact, receipt) in enumerate(zip(artifacts, inventory, strict=True)):
        entries = []
        for j, status in enumerate(bundle.EXPECTED[artifact["id"]]):
            if status != "translated":
                continue
            row = plan["rows"][j]
            if receipt["rows"][j]["slice"] is None:
                raise ValueError(f"{artifact['id']}: required slice {row['id']} is missing")
            layout = "buffer"
            if row["signature"] == "registers":
                cfg = row["id"] in artifact.get("cfgRows", []) or artifact["registerMode"] == "cfg"
                layout = "acyclic" if cfg else "straight"
            entries.append(f"⟨{bundle.lean_row(row)}, slice{i}_{j}, .{layout}⟩")
        pieces.append(f"""
def artifact{i} : Artifact := {bundle.lean_artifact(receipt["artifact"])}
def entries{i} : List Entry := {bundle.lean_list(entries)}
def manifest{i} := manifest plan.name artifact{i} entries{i}
def checker{i} := checker artifact{i} entries{i} build{i}.rows
def record{i} := record bundle.name build{i}
def wire{i} : ByteArray := include_bytes "{i}.dasl"

theorem encoded{i} : TranslationRecord.wireEncode? record{i} = some wire{i} :=
  encode_exact _ _ rfl (@of_decide_eq_true _ (Wire.Bounds.value _) rfl) rfl rfl
theorem decoded{i} : TranslationRecord.wireDecode? wire{i} = some record{i} :=
  TranslationRecord.wire_roundtrip encoded{i}
theorem accepted{i} : TranslationRecord.checkWire checker{i} manifest{i} wire{i} = some record{i} :=
  Option.filter_eq_some_iff.mpr ⟨decoded{i}, by decide +kernel⟩
theorem syntax{i} : TranslationRecord.Syntactic checker{i} manifest{i} record{i} :=
  (TranslationRecord.checkWire_iff.mp accepted{i}).2

def semantics{i} := semantics plan.name artifact{i} entries{i} build{i}.rows

theorem firstReturn{i} : semantics{i}.Valid record{i} := by
  dasl_replay wire{i} as record{i} against manifest{i} using
    (show semantics{i}.Sound from sound) decoded_by decoded{i}
  case model => rfl
  case binding => exact fun row member => ⟨syntax{i}.1, (syntax{i}.2.2.2.2.1 row member).1⟩
  case coverage => exact TranslationRecord.coverage_of_manifest syntax{i} (fun _ h => h)
  case memory => exact fun _ _ => trivial
""")
    pieces.append(regressions)
    return "\n".join(pieces) + "\nend SqliteLeafBundleReplay\n"


def coverage(plan, inventory, candidate, out):
    totals = Counter()
    builds = []
    for receipt, offer in zip(inventory, candidate["builds"], strict=True):
        artifact = receipt["artifact"]
        expected = bundle.EXPECTED[artifact["id"]]
        rows = []
        counts = Counter()
        for declared, found, row, wanted in zip(
                plan["rows"], receipt["rows"], offer["rows"], expected, strict=True):
            outcome = row["outcome"]
            if outcome["status"] != wanted:
                raise ValueError(f"{artifact['id']}/{found['id']}: expected {wanted}, got {outcome['status']}")
            status = "accepted" if wanted == "translated" else wanted
            counts[status] += 1
            evidence = {"accepted": "kernel-checked-typed-body-and-wire",
                        "missing": "no-defined-stt-func-in-admitted-static-symbol-table",
                        "unsupported": "present-in-inventory-producer-abstention"}[status]
            entry = {**declared, "status": status, "evidence": evidence, "slice": found["slice"]}
            if status == "unsupported":
                entry["reason"] = outcome["reason"]
            if status == "accepted":
                mode = outcome["body"]["mode"]
                entry.update(daslKind="buffer" if mode == "buffer" else "pure",
                             targetRef=declared["id"] + "/body/v1", targetRepresentation=TARGET_REPRESENTATION[mode])
            rows.append(entry)
        totals.update(counts)
        wire = out / f"{len(builds)}.dasl"
        builds.append({"artifact": artifact, "wire": wire.name,
                       "wireSha256": sha256(wire.read_bytes()).hexdigest(),
                       "counts": count_fields(counts), "rows": rows})
        print(f"{artifact['id']}: {count_fields(counts)}", flush=True)
    bundle.write_json(out / "coverage.json", {
        "version": 1, "bundle": plan["name"], "imports": plan["imports"],
        "totals": count_fields(totals), "builds": builds,
    })
    print(f"total: {count_fields(totals)}")


def count_fields(counts):
    return {key: counts[key] for key in ("accepted", "missing", "unsupported")}


def run(args, scratch):
    out = args.out.resolve()
    if args.wires and out == args.wires.resolve():
        raise ValueError("use a separate replay output directory")
    out.mkdir(parents=True, exist_ok=True)
    (out / "coverage.json").unlink(missing_ok=True)
    profile = json.loads(bundle.PROFILE.read_text(encoding="utf-8"))
    plan, artifacts = profile["manifest"], profile["builds"]
    if not args.linked_only:
        obj = args.et_rel.resolve() if args.et_rel else scratch / "sqlite3.o"
        if not args.et_rel:
            build_object(obj)
        artifacts = [*artifacts, {**profile["relocatable"], "path": obj}]
    inventory = fresh_inventory(plan, artifacts, scratch)
    bundle.write_json(out / "inventory.json", inventory)

    targets = [TARGET, "+Silmaril.Formats.Dasl.TranslationRecord.Tactic",
               "+Silmaril.Data.IncludeBytes", "+Silmaril.Semantics.TranslationCeiling.Defs"]
    if not args.candidate:
        targets.append("sqlite-pure-propose")
    pure.run(pure.LAKE, "build", "--wfail", *targets)
    if args.candidate:
        candidate = json.loads(args.candidate.read_text(encoding="utf-8"))
    else:
        candidate = bundle.propose(plan, artifacts, inventory, scratch / "object.json")
    bundle.write_json(out / "candidate.json", candidate)
    if args.wires:
        for i in range(len(artifacts)):
            filename = f"{i}.dasl"
            (out / filename).write_bytes((args.wires / filename).read_bytes())
    else:
        emit(plan, inventory, candidate, out, scratch)
    # Re-read independently of the candidate and emission process.
    replay_inventory = bundle.extract(plan, artifacts)
    replay = proposal_source(plan, replay_inventory, candidate)
    pure.check_module(out, MODULE, replay_source(replay, plan, artifacts, replay_inventory))
    pure.replay("Silmaril.Proofs.Elf.LeafBundle.Dasl.Sound", out)
    coverage(plan, replay_inventory, candidate, out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--et-rel", type=Path, help="use an existing pinned ET_REL")
    inputs.add_argument("--linked-only", action="store_true", help="check only the three vendored files")
    parser.add_argument("--candidate", type=Path, help="replay a saved producer candidate")
    parser.add_argument("--wires", type=Path, help="read saved DASL records from this directory")
    args = parser.parse_args()
    if args.wires and not args.candidate:
        parser.error("--wires requires --candidate for typed target resolution")
    try:
        with tempfile.TemporaryDirectory(prefix="sqlite-leaf-dasl-") as tmp:
            run(args, Path(tmp))
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
