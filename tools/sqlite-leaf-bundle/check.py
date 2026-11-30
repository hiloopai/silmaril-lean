#!/usr/bin/env python3
"""Propose and independently replay a typed bundle over a pinned ELF inventory."""

import argparse
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile

TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parents[1]
PROFILE = TOOLS / "profile.json"


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


elf = load_module("leaf_bundle_elf", TOOLS / "elf.py")
pure = load_module("leaf_bundle_pure", TOOLS.parent / "sqlite-pure-leaf" / "check.py")

KINDS = ("shared", "executable", "relocatable")
SIGNATURES = ("registers", "readBE32", "writeBE32")
FRAMES = ("returnSlot", "read4ThenReturn", "write4ThenReturn")
EXTENT_FIELDS = ("sha256", "symbolTable", "symbolIndex", "sectionIndex", "fileOffset",
                 "address", "size")
BUFFER_RECIPES = {
    "readBE32": ("8b070fc8c3", ["result", ["bswap", ["loadLE"]]]),
    "writeBE32": ("0fce8937c3", ["storeLE", ["bswap", ["arg"]]]),
}
EXPECTED = {
    "gcc-Og": ["translated", "translated", "translated", "translated"],
    "gcc-O2": ["translated", "missing", "missing", "translated"],
    "gcc-O0": ["unsupported", "unsupported", "unsupported", "unsupported"],
    "gcc14-O2-no-inline-rel": ["translated", "translated", "translated", "translated"],
}


def artifact_id(artifact):
    return {key: artifact[key] for key in ("id", "sha256", "kind")}


def extract(manifest, artifacts):
    inventory = []
    for artifact in artifacts:
        image = elf.Elf((ROOT / artifact["path"]).read_bytes(), artifact)
        symbols = image.symbols(row["symbol"] for row in manifest["rows"])
        inventory.append({
            "artifact": artifact_id(artifact),
            "rows": [{"id": row["id"], "symbol": row["symbol"],
                      "slice": symbols.get(row["symbol"])} for row in manifest["rows"]],
        })
    return inventory


def propose_body(mode, signature, source, scratch):
    if signature == "registers":
        obj = {"base": source["extent"]["address"], "entryOffset": 0, "abi": "sysv64",
               "relocationOffsets": [], "bytes": source["bytes"]}
        try:
            result = pure.propose(scratch, obj, {"straight": "--registers", "cfg": "--cfg"}[mode])
        except subprocess.TimeoutExpired:
            return None, "register producer timed out"
        if result.returncode:
            reason = result.stderr.strip().removeprefix("uncaught exception: ")
            return None, reason or f"register producer exited with status {result.returncode}"
        return {"mode": mode, "ir": json.loads(result.stdout)}, None
    encoding, body = BUFFER_RECIPES[signature]
    if bytes(source["bytes"]).hex() != encoding:
        return None, "no whole-function MOV/BSWAP/RET recipe"
    return {"mode": "buffer", "ir": body}, None


def propose(manifest, artifacts, inventory, scratch):
    builds = []
    for artifact, receipt in zip(artifacts, inventory, strict=True):
        rows = []
        for row, found in zip(manifest["rows"], receipt["rows"], strict=True):
            source = found["slice"]
            if source is None:
                outcome = {"status": "missing"}
            else:
                if source["hasRelocation"]:
                    body, reason = None, "relocation targets the code section or executable image"
                else:
                    mode = ("cfg" if row["id"] in artifact.get("cfgRows", [])
                            else artifact["registerMode"])
                    body, reason = propose_body(mode, row["signature"], source, scratch)
                outcome = {"extent": source["extent"]}
                if body is None:
                    outcome.update(status="unsupported", reason=reason)
                else:
                    outcome.update(status="translated", body=body)
            rows.append({**row, "outcome": outcome})
        builds.append({"artifact": artifact_id(artifact), "rows": rows})
    return {"name": manifest["name"], "builds": builds}


def require_fields(obj, *keys):
    if not isinstance(obj, dict) or obj.keys() != set(keys):
        raise ValueError(f"expected fields {', '.join(keys)}")


def lean_string(value):
    if not isinstance(value, str):
        raise ValueError("expected a string")
    # Lean accepts backslash escapes for quotes, backslashes and common control characters.
    return '"' + "".join(
        {"\n": "\\n", "\r": "\\r", "\t": "\\t", '"': '\\"', "\\": "\\\\"}.get(
            c, f"\\x{ord(c):02x}" if ord(c) < 32 or ord(c) == 127 else c
        ) for c in value
    ) + '"'


def lean_enum(value, choices):
    if value not in choices:
        raise ValueError(f"unexpected constructor {value!r}")
    return "." + value


def lean_decl(row):
    abi = lean_enum(row["abi"], ("sysv64", "ms64", "data"))
    return (f"⟨{lean_string(row['id'])}, {lean_enum(row['signature'], SIGNATURES)}, "
            f"{abi}, {lean_enum(row['frame'], FRAMES)}⟩")


def lean_row(row):
    require_fields(row, "id", "symbol", "signature", "abi", "frame")
    return f"⟨{lean_decl(row)}, {lean_string(row['symbol'])}⟩"


def lean_artifact(artifact):
    require_fields(artifact, "id", "sha256", "kind")
    return (f"⟨{lean_string(artifact['id'])}, {lean_string(artifact['sha256'])}, "
            f"{lean_enum(artifact['kind'], KINDS)}⟩")


def lean_extent(extent):
    require_fields(extent, *EXTENT_FIELDS)
    values = [extent[key] for key in EXTENT_FIELDS[1:]]
    if not all(pure.uint(value, 64) for value in values):
        raise ValueError("expected 64-bit ELF extent coordinates")
    return "⟨" + ", ".join([lean_string(extent["sha256"]), *map(str, values)]) + "⟩"


def lean_list(terms):
    return "[" + ", ".join(terms) + "]"


def lean_buffer_expr(expr):
    match expr:
        case ["arg"] | ["loadLE"]:
            return "." + expr[0]
        case ["bswap", value]:
            return f".bswap ({lean_buffer_expr(value)})"
        case _:
            raise ValueError("unsupported buffer recipe expression")


def lean_body(signature, body):
    require_fields(body, "mode", "ir")
    match signature, body["mode"], body["ir"]:
        case "registers", "straight", ops:
            return f".straight {pure.render_register_ops(ops)}"
        case "registers", "cfg", program:
            return f".cfg {pure.render_cfg(program)}"
        case ("readBE32" | "writeBE32"), "buffer", ["result" | "storeLE" as tag, expr]:
            return f".{tag} ({lean_buffer_expr(expr)})"
        case _:
            raise ValueError("candidate body is outside its declared signature or producer grammar")


HEADER = """module

public import Silmaril.Elf.LeafBundle.Thms

@[expose] public section

namespace SqliteLeafBundleReplay

open Silmaril.Elf.LeafBundle
open Silmaril.X86

"""


def render_inputs(manifest, inventory, candidate):
    require_fields(manifest, "name", "rows", "imports")
    require_fields(candidate, "name", "builds")
    rows = lean_list(map(lean_row, manifest["rows"]))
    imports = lean_list(map(lean_decl, manifest["imports"]))
    terms = [HEADER, f"def plan : Manifest := ⟨{lean_string(manifest['name'])}, {rows}, {imports}⟩"]
    builds, receipts = [], []
    for i, (receipt, proposal) in enumerate(zip(inventory, candidate["builds"], strict=True)):
        require_fields(proposal, "artifact", "rows")
        offered_rows, observed_rows = [], []
        for j, (found, offer) in enumerate(zip(receipt["rows"], proposal["rows"], strict=True)):
            index = f"{i}_{j}"
            source = found["slice"]
            slice_term = "none"
            if source is not None:
                terms.append(f"def slice{index} : Slice := "
                             f"⟨{lean_extent(source['extent'])}, {source['bytes']}, "
                             f"{str(source['hasRelocation']).lower()}⟩")
                slice_term = f"some slice{index}"
            terms.append(f"def receipt{index} : RowReceipt := ⟨{lean_string(found['id'])}, "
                         f"{lean_string(found['symbol'])}, {slice_term}⟩")
            observed_rows.append(f"receipt{index}")

            row = {key: value for key, value in offer.items() if key != "outcome"}
            outcome = offer["outcome"]
            row_term = lean_row(row)
            match outcome["status"]:
                case "missing":
                    require_fields(outcome, "status")
                    outcome_term = ".missing"
                case "unsupported":
                    require_fields(outcome, "status", "extent", "reason")
                    outcome_term = (f".unsupported {lean_extent(outcome['extent'])} "
                                    f"{lean_string(outcome['reason'])}")
                case "translated":
                    require_fields(outcome, "status", "extent", "body")
                    sig = lean_enum(row["signature"], SIGNATURES)
                    terms.append(f"def body{index} : Body {sig} := "
                                 f"{lean_body(row['signature'], outcome['body'])}")
                    outcome_term = f".translated {lean_extent(outcome['extent'])} body{index}"
                case _:
                    raise ValueError("unknown proposal outcome")
            terms.append(f"def offer{index} : OfferedRow := "
                         f"⟨{row_term}, receipt{index}, {outcome_term}⟩")
            offered_rows.append(f"offer{index}")
        terms.append(f"def build{i} : Build := "
                     f"⟨{lean_artifact(proposal['artifact'])}, {lean_list(offered_rows)}⟩")
        builds.append(f"build{i}")
        receipts.append(f"⟨{lean_artifact(receipt['artifact'])}, {lean_list(observed_rows)}⟩")
    terms.extend([
        f"def inventory : List BuildReceipt := {lean_list(receipts)}",
        f"def bundle : Bundle := ⟨{lean_string(candidate['name'])}, {lean_list(builds)}⟩",
    ])
    return "\n\n".join(terms) + "\n\n"



def render(manifest, inventory, candidate):
    return render_inputs(manifest, inventory, candidate) + (
        "theorem reflected : bundle.check plan inventory = true := by decide +kernel\n"
        "theorem syntactic : bundle.Valid plan inventory := Bundle.check_sound reflected\n\n"
    )


def fixture_checks(candidate):
    for build in candidate["builds"]:
        actual = [row["outcome"]["status"] for row in build["rows"]]
        expected = EXPECTED[build["artifact"]["id"]]
        if actual != expected:
            raise ValueError(f"{build['artifact']['id']}: expected {expected}, got {actual}")

    terms = []
    for i, build in enumerate(candidate["builds"]):
        for j, row in enumerate(build["rows"]):
            if row["outcome"]["status"] != "translated":
                continue
            index = f"{i}_{j}"
            signature = lean_enum(row["signature"], SIGNATURES)
            terms.append(f"""theorem runtime{index} : BodyRuntime {signature} slice{index} body{index} :=
  @checkBody_runtime {signature} slice{index} body{index}
    (Bundle.row_checked (build := build{i}) (offer := offer{index}) reflected
      (by simp [bundle]) (by simp [build{i}])
      (show offer{index}.Binds slice{index} slice{index}.extent body{index} from ⟨rfl, rfl⟩)).2.2
""")
    return "\n".join(terms)


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def run(args, out):
    profile = json.loads(args.profile.read_text(encoding="utf-8"))
    manifest, artifacts = profile["manifest"], profile["builds"]
    if args.et_rel:
        artifacts = [*artifacts, {**profile["relocatable"], "path": args.et_rel.resolve()}]
    inventory = extract(manifest, artifacts)
    out.mkdir(parents=True, exist_ok=True)
    (out / "manifest.json").unlink(missing_ok=True)
    write_json(out / "inventory.json", inventory)
    if args.candidate:
        candidate = json.loads(args.candidate.read_text(encoding="utf-8"))
    else:
        pure.run(pure.LAKE, "build", "--wfail", "sqlite-pure-propose")
        with tempfile.TemporaryDirectory(prefix="sqlite-leaf-propose-") as scratch:
            candidate = propose(manifest, artifacts, inventory, Path(scratch) / "object.json")
    write_json(out / "candidate.json", candidate)
    if args.propose_only:
        return
    source = render(manifest, inventory, candidate)
    fixture = args.profile.resolve() == PROFILE and not args.candidate
    targets = ["+Silmaril.Elf.LeafBundle.Thms"]
    if fixture:
        source += fixture_checks(candidate)
        targets.append("+Silmaril.Elf.Corpus.SqliteBufferLeaves.Thms")
    source += "\nend SqliteLeafBundleReplay\n"
    pure.run(pure.LAKE, "build", "--wfail", *targets)
    pure.check_module(out, "SqliteLeafBundleReplay", source)
    if fixture:
        checks = (TOOLS / "SqliteLeafBundleChecks.lean").read_text(encoding="utf-8")
        pure.check_module(out, "SqliteLeafBundleChecks", checks)
    pure.replay("Silmaril.Elf.LeafBundle.Defs", out)
    pure.replay("Silmaril.Proofs.Elf.LeafBundle.Sound", out)
    pure.replay("Silmaril.Elf.LeafBundle.Thms", out)
    builds = [{"artifact": build["artifact"],
               "rows": [{"id": row["id"], **{key: value for key, value in row["outcome"].items()
                                            if key != "body"}} for row in build["rows"]]}
              for build in candidate["builds"]]
    write_json(out / "manifest.json", {**manifest, "builds": builds})
    for build in builds:
        counts = {status: sum(row["status"] == status for row in build["rows"])
                  for status in ("translated", "missing", "unsupported")}
        print(f"{build['artifact']['id']} {counts}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", type=Path, default=PROFILE)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--et-rel", type=Path, help="also replay the exact pinned SQLite ET_REL")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--propose-only", action="store_true", help="emit candidate without checking")
    mode.add_argument("--candidate", type=Path, help="independently check a supplied candidate JSON")
    args = parser.parse_args()
    if args.propose_only and not args.out:
        parser.error("--propose-only requires --out to retain the candidate")
    try:
        if args.out:
            run(args, args.out.resolve())
        else:
            with tempfile.TemporaryDirectory(prefix="sqlite-leaf-bundle-") as scratch:
                run(args, Path(scratch))
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
