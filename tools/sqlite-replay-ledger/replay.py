#!/usr/bin/env python3
"""Rebuild the pinned SQLite replay ledger from ELF files and kernel checks."""

import argparse
from collections import Counter, defaultdict
from copy import deepcopy
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TOOLS = HERE.parent
BASELINE = "44cd86269f54efd2f34fc014b0ca02d03bee5c31"
LEGACY = ROOT / "corpus/sqlite/equivalence/native-compilers"
LAKE = os.environ.get("LAKE", "lake")
FIXTURE = TOOLS / "sqlite-pure-fixture"
sys.path.insert(0, str(FIXTURE))
from scan import CLONE, DECODE, JCC, PADDING, run as capture  # noqa: E402


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


bundle = load_module("ledger_bundle", TOOLS / "sqlite-leaf-bundle/check.py")
pure = bundle.pure


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write(path, value):
    path.write_bytes(report_bytes(value))


def report_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")


def run(*args):
    subprocess.run(args, cwd=ROOT, check=True)


def python(script, *args):
    run(sys.executable, "-B", script, *args)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def baseline_inputs(paths):
    # The fixtures and replay drivers must stay at the audit revision even
    # when this ledger gains new adapters on a later main.
    for relative in paths:
        old = subprocess.check_output(["git", "show", f"{BASELINE}:{relative}"], cwd=ROOT)
        require((ROOT / relative).read_bytes() == old, f"baseline input changed: {relative}")


def normalize(body, scratch, calls):
    scratch.write_bytes(body)
    text = capture("objdump", "-Dzw", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", scratch)
    decoded = []
    end = 0
    for line in text.splitlines():
        if match := DECODE.match(line):
            offset, raw, asm = int(match[1], 16), bytes.fromhex(match[2]), match[3]
            require(offset == end and body[offset:offset + len(raw)] == raw,
                    "disassembly does not partition the exact extent")
            end += len(raw)
            asm = " ".join(asm.split("#", 1)[0].split())
            require(asm and ".byte" not in asm and "(bad)" not in asm, "incomplete instruction decode")
            decoded.append((offset, asm))
    require(end == len(body), "short disassembly")
    meaningful = [(offset, asm) for offset, asm in decoded if not PADDING.match(asm)]
    # Resolve direct branches to instruction ordinals. Removing NOPs can
    # move the ordinal, so also resolve a target that lands on a removed NOP.
    labels = {offset: sum(pc < offset for pc, _ in meaningful) for offset, _ in decoded}
    stream = []
    for offset, asm in meaningful:
        op, _, operands = asm.partition(" ")
        if op in JCC | {"jmp", "call"}:
            target = re.fullmatch(r"0x([0-9a-f]+)", operands)
            if op == "call" and offset in calls:
                require(target and int(target[1], 16) == calls[offset][0] % (1 << 64),
                        "normalized CALL does not target the checked entry")
                asm = f"call {calls[offset][1]}"
            elif target and int(target[1], 16) in labels:
                asm = f"{op} instruction {labels[int(target[1], 16)]}"
        stream.append(asm)
    return stream


class Ledger:
    def __init__(self, out, config):
        self.out = out
        self.config = config
        self.profiles = {}
        self.images = {}
        self.rows = {}
        self.bodies = {}
        self.streams = {}
        self.windows = []

    def add_profile(self, name, path, sha, kind="shared"):
        data = pure.pinned_file(path, sha)
        self.profiles[name] = {"sha256": sha, "kind": kind}
        self.images[name] = bundle.elf.Elf(data, {"id": name, "sha256": sha, "kind": kind})

    def body(self, data, calls=None, normalized=None):
        body_sha = digest(data)
        if body_sha not in self.bodies or calls or normalized is not None:
            stream = normalized if normalized is not None else normalize(
                data, self.out / "disassembly.bin", calls or {})
            stream_sha = digest(json.dumps(stream, separators=(",", ":")).encode())
            self.streams[stream_sha] = stream
            if body_sha in self.bodies:
                require(self.bodies[body_sha]["stream"] == stream_sha, "body has conflicting normalized streams")
            self.bodies[body_sha] = {"hex": data.hex(), "stream": stream_sha}
        return body_sha

    def row(self, profile, symbol, scope, proof=None, *, expected=None, reason=None, calls=None,
            normalized=None):
        image = self.images[profile]
        found = image.symbols([symbol]).get(symbol)
        if expected is not None:
            require(found is not None, f"{profile}/{symbol}: missing expected symbol")
            ext = found["extent"]
            observed = (ext["symbolIndex"], ext["address"], ext["fileOffset"], ext["size"],
                        digest(bytes(found["bytes"])))
            require(observed == expected, f"{profile}/{symbol}: extent or body differs from replay receipt")
        index = found["extent"]["symbolIndex"] if found else None
        key = profile, symbol, index
        if key not in self.rows:
            role = self.config["names"].get(symbol)
            if role is None:
                clone = CLONE.search(symbol)
                require(not (clone and proof), f"{symbol}: accepted specialization needs an explicit name mapping")
                role = {"name": symbol, "kind": "compiler-clone" if clone else "exact"}
            self.rows[key] = {"profile": profile, "symbol": symbol, "name": role["name"], "abi": "sysv64",
                              "name_kind": role["kind"], "extent": found and found["extent"],
                              "status": "missing" if found is None else "unsupported", "evidence": []}
            if found:
                self.rows[key]["body_sha256"] = digest(bytes(found["bytes"]))
                self.rows[key]["has_relocation"] = found["hasRelocation"]
        row = self.rows[key]
        evidence = {"scope": scope, "status": "missing" if found is None else "unsupported"}
        if proof is not None:
            require(found and not found["hasRelocation"], f"{profile}/{symbol}: inadmissible proof extent")
            data = bytes(found["bytes"])
            require(self.body(data, calls, normalized) == row["body_sha256"], "inconsistent exact body")
            row["status"] = "accepted"
            evidence.update(status="accepted", **proof)
        elif reason:
            evidence["reason"] = reason
        row["evidence"].append(evidence)
        return row

    def result(self):
        rows = sorted(self.rows.values(), key=lambda r: (r["profile"], r["symbol"]))
        counts = defaultdict(Counter)
        aliases = defaultdict(list)
        for row in rows:
            counts[row["profile"]][row["status"]] += 1
            if ext := row["extent"]:
                aliases[ext["sha256"], ext["address"], ext["size"], ext["fileOffset"]].append(row)
        for matches in aliases.values():
            names = sorted({row["symbol"] for row in matches})
            if len(names) > 1:
                for row in matches:
                    row["same_extent_symbols"] = [name for name in names if name != row["symbol"]]
        final = [r for r in rows if r["status"] == "accepted"
                 and self.profiles[r["profile"]]["kind"] != "relocatable"]
        direct = [r for r in rows if r["status"] == "accepted"
                  and self.profiles[r["profile"]]["kind"] == "relocatable"]
        totals = {}
        for kind, accepted in (("final_elf", final), ("et_rel", direct)):
            names = sorted({r["name"] for r in accepted})
            bodies = {r["body_sha256"] for r in accepted}
            totals[kind] = {
                "names": len(names), "name_list": names,
                "symbol_spellings": len({r["symbol"] for r in accepted}),
                "exact_symbol_entries": len(accepted), "byte_distinct_bodies": len(bodies),
                "normalized_streams": len({self.bodies[b]["stream"] for b in bodies}),
                "proof_families": sorted({e["family"] for r in accepted for e in r["evidence"]
                                          if e["status"] == "accepted"}),
            }
        profiles = {name: {**pin, "counts": {k: counts[name][k] for k in ("accepted", "missing", "unsupported")}}
                    for name, pin in self.profiles.items()}
        wrappers = [r for r in final if r["name_kind"] == "guarded-one-byte-varint"]
        return {
            "schema": 1, "baseline": BASELINE, "profiles": profiles, "totals": totals,
            "rows": rows, "bodies": self.bodies, "normalized_streams": self.streams,
            "dependent_windows": self.windows, "families": self.config["families"],
            "audit_reconciliation": {
                "linked_entries_without_varint_wrappers": len(final) - len(wrappers),
                "linked_names_without_varint_wrappers": len({r["name"] for r in final if r not in wrappers}),
                "guarded_varint_wrapper_entries": len(wrappers),
                "dependent_reader_windows": len(self.windows),
                "mixed_inventory_entries": len(final) + len(direct) + len(self.windows),
            },
        }


def lock_view(result):
    """Pin every baseline row, including its status and exact accepted stream."""
    def fingerprint(value):
        return digest(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())

    profiles = {}
    for name, profile in result["profiles"].items():
        rows = [row for row in result["rows"] if row["profile"] == name]
        bodies = sorted({row["body_sha256"] for row in rows if row["status"] == "accepted"})
        profiles[name] = {
            **profile,
            "receipt_sha256": fingerprint([rows, {b: result["bodies"][b] for b in bodies}]),
        }
    return {"baseline": BASELINE, "profiles": profiles, "totals": result["totals"],
            "dependent_windows": len(result["dependent_windows"]),
            "windows_sha256": fingerprint(result["dependent_windows"])}


def evidence(family, module, theorem, **extra):
    return {"family": family, "module": module, "theorem": theorem, **extra}


def pure_rows(ledger, work, census, out, fixture):
    for profile, pin in fixture["profiles"].items():
        ledger.add_profile(profile, (ROOT if pin["vendored"] else work) / pin["path"], pin["sha256"])
    inventory = {profile: {(r["name"], r["address"]): r
                           for r in read(census / f"{profile}.json")["symbols"]}
                 for profile in fixture["profiles"]}
    for profile, symbols in inventory.items():
        for row in symbols.values():
            if "loop_bound" in row:
                ledger.row(profile, row["name"], "census-loop",
                           reason=f"pinned bound {row['loop_bound']}; no loop certificate in this adapter")
    for filename, module, family in (
        ("census-summary.json", "CensusFixtures", "register"),
        ("cfg-census-summary.json", "CfgCensusFixtures", "errno"),
    ):
        for receipt in read(out / filename)["rows"]:
            profile, symbol = receipt["profile"], receipt["name"]
            row = inventory[profile][symbol, receipt["address"]]
            proof = None
            if label := receipt.get("certificate"):
                theorem = f"{label}_errno" if family == "errno" else label
                proof = evidence(family, module, theorem)
            ledger.row(profile, symbol, family, proof, reason=receipt.get("blocker"),
                       expected=(row["index"], receipt["address"], receipt["file_offset"],
                                 receipt["size"], receipt["body_sha256"]))
    pins = read(pure.TIMEOUT_PINS)
    symbol = pins["symbol"]
    for profile, row in pins["profiles"].items():
        label = profile.replace("-", "_").replace(".", "") + "_" + symbol
        ledger.row(profile, symbol, "timeout", evidence("timeout", "TimeoutFixtures", label + "_timeout",
                   macros_sha256=row["macros_sha256"]),
                   expected=(row["index"], row["address"], row["file_offset"], row["size"], row["body_sha256"]))
    for profile in ("corpus", "matrix-3.54.1-clang"):
        for symbol, name in (("sqlite3_libversion_number", "versionNumber"),
                             ("sqlite3_threadsafe", "threadsafe"), ("sqlite3MemRoundup", "memRoundup")):
            ledger.row(profile, symbol, "elf-leaf",
                       evidence("elf-leaf", "tools/sqlite-leaf-check/Replay.lean", f"SqliteLeafReplay.{name}Run"))


def dasl_rows(ledger, out, et_rel):
    dasl = load_module("ledger_dasl", TOOLS / "sqlite-leaf-bundle/dasl.py")
    dasl.build_object(et_rel)
    python(TOOLS / "sqlite-leaf-bundle/dasl.py", "--et-rel", et_rel, "--out", out)
    pins = read(bundle.PROFILE)
    for pin in pins["builds"] + [pins["relocatable"]]:
        if pin["id"] != "gcc-O2":
            ledger.add_profile(pin["id"], ROOT / pin["path"] if "path" in pin else et_rel,
                               pin["sha256"], pin["kind"])
    for build_index, build in enumerate(read(out / "coverage.json")["builds"]):
        artifact = build["artifact"]
        profile = "corpus" if artifact["id"] == "gcc-O2" else artifact["id"]
        require(artifact["sha256"] == ledger.profiles[profile]["sha256"], "DASL artifact ID mapping changed")
        for row in build["rows"]:
            proof = None
            if row["status"] == "accepted":
                family = row["targetRepresentation"]
                proof = evidence(family, "SqliteLeafBundleDaslReplay",
                                 f"SqliteLeafBundleReplay.firstReturn{build_index}",
                                 wire_sha256=build["wireSha256"], logical_id=row["id"], frame_kind=row["frame"])
            actual = ledger.row(profile, row["symbol"], f"dasl/{artifact['id']}", proof,
                                reason=row.get("reason"))
            found = row["slice"]
            require(actual["extent"] == (found and found["extent"]), "DASL receipt extent mismatch")
            if found:
                require(actual["body_sha256"] == digest(bytes(found["bytes"])), "DASL receipt byte mismatch")


def audit_module(out, name, source):
    log = out / f"{name}.axioms.txt"
    # Run the independent replay driver as well as checking the transitive
    # axiom footprints printed by the executable fixture.
    (out / f"{name}.lean").write_text(source, encoding="utf-8")
    with log.open("w", encoding="utf-8") as stream:
        subprocess.run([LAKE, "env", "lean", "-DwarningAsError=true", "--root", out,
                        "-o", out / f"{name}.olean", out / f"{name}.lean"],
                       cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT, check=True)
    output = log.read_text()
    footprints = re.findall(r"depends on axioms: \[([^\]]*)\]", output)
    require(footprints or "does not depend on any axioms" in output, f"{name}: no axiom audit")
    for footprint in footprints:
        require({axiom.strip() for axiom in footprint.split(",")} <= {"propext", "Classical.choice", "Quot.sound"},
                f"{name}: unexpected transitive axioms: {footprint}")
    pure.replay(name, out)


def legacy_rows(ledger, out, clang):
    native = read(LEGACY / "manifest.json")
    gcc, alternate = native["endpoints"]
    ledger.add_profile("legacy-clang", clang, alternate["sha256"])
    for pair in native["pairs"]:
        symbol = pair["function_symbol"]
        check = out / "NativePairInput.lean"
        python(LEGACY / "verify.py", "--symbol", symbol, "--clang", clang, "--lean-check", check)
        root = pair.get("root", native["root"])
        run(LAKE, "build", "--wfail", f"+{root}")
        pure.replay(root, out)
        audit_module(out, "StrLengthPair" if symbol == "sqlite3_str_length" else "VersionPair",
                     "module\n\n" + check.read_text(encoding="utf-8"))
        for profile, endpoint in (("corpus", gcc), ("legacy-clang", alternate)):
            pin = endpoint["functions"][symbol]
            family = "str-length" if symbol == "sqlite3_str_length" else "version-pair"
            proof = evidence(family, root, pair["declaration"],
                             dynamic_symbol_index=pin["symbol_index"])
            if family == "str-length" and profile == "corpus":
                proof["additional_file_theorem"] = (
                    "Silmaril.Elf.Corpus.SqliteNativeCompilers.GccStrLengthFile.CFG.symbol_code_at")
            row = ledger.row(profile, symbol, family, proof)
            ext = row["extent"]
            require((ext["address"], ext["size"], ext["fileOffset"], row["body_sha256"])
                    == (pin["address"], pin["size"], pin["file_offset"], pin["code_sha256"]),
                    f"{profile}: native compiler .symtab/.dynsym disagreement")
    check = "Silmaril.Elf.Corpus.SqliteNativeCompilers.GccStrLengthFile.CFG.Thms"
    run(LAKE, "build", "--wfail", f"+{check}")
    pure.replay(check, out)


def varint_rows(ledger, work, out, fixture):
    path = work / fixture["profiles"]["matrix-3.54.1-gcc"]["path"]
    run("bash", TOOLS / "sqlite-matrix-varint/check.sh", path)
    root = "Silmaril.Elf.Corpus.SqliteOneByteVarint"
    for module in (root + ".Thms", "Silmaril.Proofs.Elf.Corpus.SqliteOneByteVarint.Run", root + ".Checks"):
        pure.replay(module, out)
    for profile, caller, reader, caller_index, reader_index, caller_sha, module, theorem in (
        ("corpus", 0x117b0, 0x10a40, 74, 27,
         "e51e80745b69d060c89aa80ab417ec3c4214e13adbdfd07eac96f6c677acdef0", root + ".Thms",
         root + ".firstReturn"),
        ("matrix-3.54.1-gcc", 0xf140, 0xe700, 64, 25,
         "106601b04963e8b59af7107a434a8867359b2a640428778382117215a97a6a02", "MatrixReplay",
         root + ".Matrix.matrixFirstReturn"),
    ):
        ledger.row(profile, "btreeParseCellPtrNoPayload", "varint",
                   evidence("one-byte-varint", module, theorem),
                   expected=(caller_index, caller, caller, 50, caller_sha),
                   calls={10: (reader - caller, "sqlite3GetVarint")})
        symbol = "sqlite3GetVarint"
        found = ledger.images[profile].symbols([symbol])[symbol]
        ext, data = found["extent"], bytes(found["bytes"])
        require((ext["symbolIndex"], ext["address"], ext["size"], digest(data)) == (
            reader_index, reader, 274, "b063938e7e336bcdd972316f308635ae19227b0f5b63a0472d21185892dd529b"
        ), "varint reader symbol disagrees with checked dependency")
        window = data[:56]
        require(digest(window) == "98d4342657a0a7833bdc244b0593229a582dd13bd3a2938b1164e59500a35566",
                "varint dependency window changed")
        ledger.windows.append({
            "profile": profile, "symbol": symbol, "extent": ext,
            "full_symbol_sha256": digest(data), "window_sha256": digest(window),
            "window_size": len(window), "window_hex": window.hex(),
            "family": "one-byte-varint", "module": module,
            "theorem": root + (".file_codeAt" if profile == "corpus" else ".Matrix.codeAt"),
        })


def julian_row(ledger, out):
    module = "Silmaril.Elf.Corpus.SqliteJulianDay.Thms"
    run(LAKE, "build", "--wfail", "+" + module)
    python(TOOLS / "sqlite-pure-leaf/julian-day.py", out)
    receipt = read(out / "receipt.json")
    profile = "julian-day-retention"
    ledger.add_profile(profile, out / "sqlite3.o", receipt["object_sha256"], "relocatable")
    ledger.row(profile, "validJulianDay", "julian-day",
               evidence("julian-day", module, "Silmaril.Elf.Corpus.SqliteJulianDay.first_return"),
               expected=tuple(receipt[k] for k in ("symbol_index", "section_offset", "file_offset", "size",
                                                    "body_sha256")))


def changed_inputs(ledger, out, work, fixture):
    profile = "matrix-3.54.1-gcc"
    other = work / fixture["profiles"]["matrix-3.54.1-clang"]["path"]
    sha = ledger.profiles[profile]["sha256"]
    path = out / "changed-byte.so"
    data = bytearray(ledger.images[profile].data)
    data[0x286a0] ^= 1
    path.write_bytes(data)
    results = {}
    try:
        for label, substitute in (("changed-body-byte", path), ("changed-profile", other)):
            try:
                bundle.elf.Elf(substitute.read_bytes(), {"id": profile, "sha256": sha, "kind": "shared"})
            except ValueError as error:
                require("artifact digest mismatch" in str(error), f"{label}: unexpected rejection: {error}")
                results[label] = str(error)
            else:
                raise ValueError(f"{label}: accepted an altered replay input")
    finally:
        path.unlink()
    return results


def pair(ledger, symbol, profiles, module, theorem):
    entries = [next(r for r in ledger.rows.values() if r["profile"] == profile and r["symbol"] == symbol)
               for profile in profiles]
    require(all(r["status"] == "accepted" for r in entries), f"{symbol}: missing paired replay")
    bodies = [r["body_sha256"] for r in entries]
    streams = [ledger.bodies[b]["stream"] for b in bodies]
    return evidence("cross-build", module, theorem, symbol=symbol, profiles=profiles,
                    body_sha256=bodies, stream_sha256=streams, byte_distinct=len(set(bodies)) > 1,
                    meaningful_stream_difference=len(set(streams)) > 1)


def batch_row(ledger, scratch, profile, symbol, extent, hex_bytes):
    found = ledger.images[profile].symbols([symbol])[symbol]
    data = bytes(found["bytes"])
    require(found["extent"] == extent and not found["hasRelocation"] and data.hex() == hex_bytes,
            f"{profile}/{symbol}: batch receipt changed")
    return {"profile": profile, "symbol": symbol, "extent": extent, "abi": "sysv64",
            "body_sha256": digest(data), "body_hex": hex_bytes, "normalized": normalize(data, scratch, {})}


def batch_totals(ledger, batch, rows, streams_per_pair):
    by_symbol = defaultdict(list)
    for row in rows:
        profile, symbol = row["profile"], row["symbol"]
        key = profile, symbol, row["extent"]["symbolIndex"]
        require(ledger.rows[key]["status"] == "unsupported", f"{profile}/{symbol}: unexpected baseline coverage")
        by_symbol[symbol].append(row)
    require(set(by_symbol) == set(batch["domains"]), "unexpected batch symbol set")
    for symbol, pair_rows in by_symbol.items():
        require(len(pair_rows) == 2 and {r["profile"] for r in pair_rows} == {"diagnostic-gcc", "diagnostic-clang"}
                and len({r["body_sha256"] for r in pair_rows}) == streams_per_pair
                and len({tuple(r["normalized"]) for r in pair_rows}) == streams_per_pair,
                f"{symbol}: unexpected compiler pair")
    batch.update(rows=rows, distinct_names=len(by_symbol), new_exact_symbol_entries=len(rows),
                 byte_distinct_bodies=len({r["body_sha256"] for r in rows}),
                 meaningful_stream_differences=len(by_symbol) if streams_per_pair == 2 else 0)


def replay_batch_a(ledger, work, out, batch):
    driver = ROOT / "scripts/sqlite-pure-batch-a"
    python(driver / "check.py", "--matrix-dir", work)
    receipts = read(driver / "receipts.json")
    require(receipts["schema"] == "sqlite-pure-batch-a/v1", "unexpected Batch A receipt schema")
    scratch = out / "batch-a.bin"
    rows = []
    for receipt in receipts["rows"]:
        profile, symbol = receipt["profile"], receipt["symbol"]
        extent = {
            "sha256": receipts["profiles"][profile]["elf_sha256"],
            "symbolTable": receipt["symbol_table"], "symbolIndex": receipt["symbol_index"],
            "sectionIndex": receipt["section_index"], "address": receipt["entry_va"],
            "fileOffset": receipt["file_offset"], "size": receipt["size"],
        }
        row = batch_row(ledger, scratch, profile, symbol, extent, receipt["body_hex"])
        require(row["body_sha256"] == receipt["body_sha256"] and row["abi"] == receipt["abi"],
                f"{profile}/{symbol}: Batch A receipt changed")
        row.update(status="accepted", theorem=receipt["lean_theorem"], domain=batch["domains"][symbol])
        rows.append(row)
    scratch.unlink()
    batch_totals(ledger, batch, rows, streams_per_pair=1)


def replay_batch_b(ledger, work, out, batch):
    driver = TOOLS / "sqlite-pure-batch-b"
    python(driver / "replay.py", work, out / "batch-b")
    receipts = read(driver / "records.json")
    require((receipts["schema"], receipts["audit"], receipts["abi"]) == (1, BASELINE, "SysV AMD64"),
            "unexpected Batch B receipt profile")
    pairs = receipts["pairs"]
    require(pairs.keys() == batch["domains"].keys(), "unexpected Batch B downstream proof set")
    namespace = batch["namespace"]
    scratch = out / "batch-b.bin"
    rows, aliases = [], []
    for profile, report in receipts["profiles"].items():
        for symbol, receipt in report["rows"].items():
            row = batch_row(ledger, scratch, profile, symbol, receipt["extent"], receipt["bodyHex"])
            require(row["normalized"] == [op.replace(" -> instruction ", " instruction ") for op in receipt["stream"]],
                    f"{profile}/{symbol}: Batch B stream changed")
            pair = pairs[symbol]
            require(receipt["spec"] == pair["spec"], f"{profile}/{symbol}: Batch B result spec changed")
            row.update(status="accepted", theorem=f"{namespace}.{receipt['theorem']}",
                       validation_theorem=f"{namespace}.{receipt['validation']}",
                       downstream_theorem=f"{namespace}.{pair['downstreamTheorem']}",
                       evaluator=f"{namespace}.{pair['evaluator']}",
                       spec=receipt["spec"], max_retirements=receipt["maxRetirements"],
                       domain=batch["domains"][symbol])
            rows.append(row)
        receipt = report["jsonHexToIntAlias"]
        row = batch_row(ledger, scratch, profile, "jsonHexToInt", receipt["extent"], receipt["bodyHex"])
        require(receipt["coverage"] == 0 and row["body_hex"] == report["rows"]["sqlite3HexToInt"]["bodyHex"],
                f"{profile}: Batch B hex alias changed")
        row.update(coverage=0, relationship=receipt["relationship"])
        aliases.append(row)
    scratch.unlink()
    batch_totals(ledger, batch, rows, streams_per_pair=2)
    batch["aliases"] = aliases


def replay_batch_c(ledger, work, out, batch):
    driver = TOOLS / "sqlite-getters-batch-c"
    output = out / "batch-c"
    python(driver / "replay.py", work, output)
    receipts = read(output / "checked-records.json")
    require((receipts["schema"], receipts["auditMain"], receipts["crossBinaryReuseCredit"])
            == ("sqlite-getters-batch-c/v1", BASELINE, 0), "unexpected Batch C receipt profile")
    rows, seen = [], set()
    by_symbol = defaultdict(list)
    for receipt in receipts["rows"]:
        profile, symbol, extent = (receipt[k] for k in ("profile", "symbol", "extent"))
        found = ledger.images[profile].symbols([symbol])[symbol]
        data = bytes(found["bytes"])
        require(found["extent"] == extent and not found["hasRelocation"]
                and data.hex() == receipt["bodyHex"] and digest(data) == receipt["bodySha256"]
                and (receipt["abi"], receipt["entryOffset"]) == ("sysv64", 0),
                f"{profile}/{symbol}: Batch C receipt changed")
        key = profile, symbol, extent["symbolIndex"]
        require(key not in seen and ledger.rows.get(key, {}).get("status") != "accepted",
                f"{profile}/{symbol}: duplicate Batch C coverage")
        seen.add(key)
        row = {"profile": profile, "symbol": symbol, "extent": extent, "abi": receipt["abi"],
               "status": "accepted", "body_sha256": receipt["bodySha256"], "body_hex": receipt["bodyHex"],
               "normalized": receipt["instructionStream"], "theorem": receipt["theorem"],
               "contract": receipt["contract"], "domain": batch["domains"][symbol]}
        if "image" in receipt:
            row["image"] = receipt["image"]
        rows.append(row)
        by_symbol[symbol].append(row)
    require(by_symbol.keys() == batch["domains"].keys(), "unexpected Batch C symbol set")
    for symbol, pair_rows in by_symbol.items():
        prefix = "diagnostic" if symbol == "sqlite3PagerBackupPtr" else "matrix-3.54.1"
        require(len(pair_rows) == 2 and {r["profile"] for r in pair_rows} == {prefix + "-gcc", prefix + "-clang"}
                and len({tuple(r["normalized"]) for r in pair_rows}) == 1,
                f"{symbol}: unexpected Batch C compiler pair")
    batch.update(rows=rows, distinct_names=len(by_symbol), new_exact_symbol_entries=len(rows),
                 byte_distinct_bodies=len({r["body_sha256"] for r in rows}), meaningful_stream_differences=0)


def replay_batches(ledger, out, work):
    out.mkdir()
    specs = read(HERE / "batches.json")
    run("bash", ROOT / "examples/sqlite-source-spec/check-timeout.sh",
        "--matrix", work, "--out", out / "canonical")
    canonical = specs["canonical"]
    timeout = pair(ledger, "sqlite3_setlk_timeout", ("matrix-3.54.1-gcc", "matrix-3.54.1-clang"),
                   canonical["module"], canonical["theorem"])
    require(timeout["meaningful_stream_difference"], "canonical timeout streams did not differ")
    canonical.update(reuse=timeout, new_exact_symbol_entries=0)
    replay_batch_a(ledger, work, out, specs["batch_a"])
    replay_batch_b(ledger, work, out, specs["batch_b"])
    replay_batch_c(ledger, work, out, specs["batch_c"])

    related = specs["related"]
    imports = list(dict.fromkeys(item["module"] for item in related))
    run(LAKE, "build", "--wfail", *["+" + module for module in imports],
        "+Silmaril.Compiler.Clang.Json.Defs", "+Silmaril.Compiler.C.WordDiamond.Example")
    run("bash", ROOT / "tests/cfront/word-diamond/check.sh")
    python(ROOT / "examples/sqlite-source-spec/generate.py", "--clang", "clang-19")
    for module in imports:
        pure.replay(module, out)
    source = "module\n\n" + "".join(f"import {module}\n" for module in imports)
    source += "\n" + "".join(f"#print axioms {item['theorem']}\n" for item in related)
    audit_module(out, "RelatedProofs", source)
    return specs


def historical_file(revision, path):
    relative = path.relative_to(ROOT)
    return subprocess.check_output(["git", "show", f"{revision}:{relative}"], cwd=ROOT)


def verify_diagnostic_history(historical, historical_source, live, live_source):
    profiles = historical["profiles"]
    core = set(historical["pairs"])
    candidates = {"operatorMask", "countLeadingZeros"}
    require(type(live.get("schema")) is int and live["schema"] == 1,
            "unsupported diagnostic receipt schema")
    if report_bytes(live) == report_bytes(historical):
        require(report_bytes(live_source) == report_bytes(historical_source),
                "historical diagnostic source profile differs")
        return

    require(set(live["profiles"]) == set(profiles) and set(live["pairs"]) == core | candidates,
            "unexpected diagnostic profiles or pairs")
    projected = deepcopy(live)
    proof_fields = {"maxRetirements", "theorem", "syntax", "validation"}
    for tag, record in projected["profiles"].items():
        old = profiles[tag]
        require(set(record) == {"profile", "rows"}, f"{tag}: unexpected promoted diagnostic layout")
        rows = record["rows"]
        require(set(rows) == core | candidates, f"{tag}: unexpected diagnostic row names")
        for symbol in sorted(core):
            require(report_bytes(rows[symbol]) == report_bytes(old["rows"][symbol]),
                    f"{tag}/{symbol}: historical diagnostic core row differs")
        record["deferred"] = {}
        for symbol in sorted(candidates):
            row = rows.pop(symbol)
            candidate = old["deferred"][symbol]
            require(set(row) == set(candidate) | proof_fields,
                    f"{tag}/{symbol}: unexpected promoted diagnostic row fields")
            extent = {key: row[key] for key in candidate}
            require(report_bytes(extent) == report_bytes(candidate),
                    f"{tag}/{symbol}: historical diagnostic candidate differs")
            record["deferred"][symbol] = extent
    for symbol in candidates:
        del projected["pairs"][symbol]
    require(report_bytes(projected) == report_bytes(historical), "historical diagnostic manifest differs")

    source = deepcopy(live_source)
    functions = source["evidence"]["functions"]
    require(set(functions) == core | candidates, "unexpected diagnostic source functions")
    for symbol in candidates:
        del functions[symbol]
    require(report_bytes(source) == report_bytes(historical_source), "historical diagnostic source profile differs")


def replay_increment(ledger, work, out, revision):
    batches = {}
    for name, tool, pr, merge, module, profile, schema in (
        ("batch_d", "sqlite-getters-batch-d", 6444, "98094786a498ebed98cc122db4684b214167dd64",
         "Silmaril.X86.SqliteGetters.Stock35401.Thms", "matrix-3.54.1", "sqlite-getters-batch-d/v1"),
        ("diagnostic_predicates", "sqlite-diagnostic-predicates", 6456, "116668122f903cb8e25f7b85b2a39a812064e518",
         "DiagnosticPredicateResults", "diagnostic", 1),
        ("batch_e", "sqlite-getters-batch-e", 6469, "cd9ac733c1ffa8b57eab235bf4b1652c85aa01fa",
         "Silmaril.X86.SqliteGetters.Guarded.Stock35401.Thms", "matrix-3.54.1", "sqlite-getters-batch-e/v1"),
    ):
        output = out / tool
        python(TOOLS / tool / "replay.py", work, output)
        checked = output / "checked-records.json"
        if name == "diagnostic_predicates":
            historical = json.loads(historical_file(revision, TOOLS / tool / "records.json"))
            source = TOOLS / tool / "source.json"
            historical_source = historical_file(revision, source)
            verify_diagnostic_history(historical, json.loads(historical_source), read(checked), read(source))
            checked.rename(output / "live-records.json")
            write(checked, historical)
            (output / "historical-source.json").write_bytes(historical_source)
        report = read(checked)
        require(report["schema"] == schema and set(report["profiles"]) == {profile + "-gcc", profile + "-clang"},
                f"{tool}: unexpected checked manifest")
        batch = {
            "pr": pr, "merge": merge, "kind": "final-elf", "module": module,
            "contract_guide": f"tools/{tool}/README.md",
            "checked_records": str(checked.relative_to(out.parent)),
            "checked_records_sha256": digest(checked.read_bytes()),
        }
        rows = report.get("rows")
        if name == "diagnostic_predicates":
            rows = [dict(row, symbol=symbol, profile=tag, **report["pairs"][symbol])
                    for tag, record in report["profiles"].items() for symbol, row in record["rows"].items()]
            batch["open_candidates"] = {tag: record["deferred"] for tag, record in report["profiles"].items()}
            batch["checked_source_profile"] = {"path": str(source.relative_to(ROOT)),
                                               "sha256": digest(historical_source)}
        converted = []
        for receipt in rows:
            tag, symbol, extent = (receipt[key] for key in ("profile", "symbol", "extent"))
            row = batch_row(ledger, output / "disassembly.bin", tag, symbol, extent, receipt["bodyHex"])
            require(row["body_sha256"] == receipt["bodySha256"], f"{tag}/{symbol}: body hash mismatch")
            if "abi" in receipt:
                require((receipt["abi"], receipt["entryOffset"]) == ("sysv64", 0),
                        f"{tag}/{symbol}: unexpected entry convention")
            if "stream" in receipt:
                require(row["normalized"] == [op.replace(" -> instruction ", " instruction ")
                                               for op in receipt["stream"]],
                        f"{tag}/{symbol}: diagnostic stream mismatch")
            details = {key: receipt[key] for key in (
                "reads", "fieldReadBound", "plan", "spec", "query", "pairedTheorem",
                "syntax", "validation", "maxRetirements", "source", "sharedResultTheorem",
            ) if key in receipt}
            converted.append(dict(row, status="accepted", theorem=receipt["theorem"], **details))
        (output / "disassembly.bin").unlink()
        batch["rows"] = converted
        batch["compiler_pairs"] = increment_pairs(name, converted, profile)
        batch.update(
            distinct_names=len(batch["compiler_pairs"]),
            new_exact_symbol_entries=len(converted),
            byte_distinct_bodies=len({row["body_sha256"] for row in converted}),
            meaningful_stream_differences=sum(pair["meaningful_stream_difference"]
                                              for pair in batch["compiler_pairs"]),
        )
        batches[name] = batch
    require([(b["distinct_names"], b["new_exact_symbol_entries"], b["meaningful_stream_differences"])
             for b in batches.values()] == [(7, 14, 0), (2, 4, 2), (7, 14, 6)],
            "unexpected increment counts")
    return batches


def increment_pairs(name, rows, profile):
    by_symbol = defaultdict(list)
    for row in rows:
        by_symbol[row["symbol"]].append(row)
    pairs = []
    for symbol, entries in sorted(by_symbol.items()):
        require(len(entries) == 2 and {r["profile"] for r in entries} == {profile + "-gcc", profile + "-clang"},
                f"{symbol}: incomplete compiler pair")
        byte_distinct = len({r["body_sha256"] for r in entries}) == 2
        different = entries[0]["normalized"] != entries[1]["normalized"]
        require(byte_distinct == different, f"{symbol}: unexpected padding or displacement difference")
        report = {"symbol": symbol, "byte_distinct": byte_distinct, "meaningful_stream_difference": different,
                  "reuse_credit": False}
        if name == "diagnostic_predicates":
            theorem = entries[0]["sharedResultTheorem"]
            require(different and theorem == entries[1]["sharedResultTheorem"],
                    f"{symbol}: missing shared downstream theorem on differing streams")
            report.update(reuse_credit=True, downstream_theorem=theorem)
        elif name == "batch_e":
            theorem = entries[0]["pairedTheorem"]
            require(theorem == entries[1]["pairedTheorem"], f"{symbol}: mismatched paired theorem")
            # The paired theorem consumes two Correct proofs whose results are
            # already established by compiler-indexed executions.
            report["agreement_after_correctness"] = theorem
        pairs.append(report)
    return pairs


def promote(ledger, batches, keys):
    for key in keys:
        batch = batches[key]
        for row in batch["rows"]:
            profile, symbol, extent = (row[k] for k in ("profile", "symbol", "extent"))
            identity = profile, symbol, extent["symbolIndex"]
            require(ledger.profiles[profile]["kind"] == "shared"
                    and ledger.rows.get(identity, {}).get("status") != "accepted",
                    f"{profile}/{symbol}: overlapping linked coverage")
            expected = (extent["symbolIndex"], extent["address"], extent["fileOffset"], extent["size"],
                        row["body_sha256"])
            actual = ledger.row(profile, symbol, key, evidence(key, batch["module"], row["theorem"]),
                                expected=expected, normalized=row["normalized"])
            require(actual["extent"] == extent, f"{profile}/{symbol}: linked extent mismatch")


def linked_entries(result):
    rows = [row for row in result["rows"] if row["status"] == "accepted"
            and result["profiles"][row["profile"]]["kind"] == "shared"]
    keys = {tuple(row["extent"][k] for k in ("sha256", "symbolTable", "symbolIndex")) for row in rows}
    require(len(keys) == len(rows), "duplicate linked artifact/table/symbol identity")
    return keys


def reuse_pairs(first, increment):
    batch_b = first["batches"]["batch_b"]
    batch_b_proofs = {row["symbol"]: row["downstream_theorem"] for row in batch_b["rows"]}
    reuse = [{"symbol": first["comparisons"][0]["symbol"], "theorem": first["comparisons"][0]["theorem"]},
             {"symbol": first["batches"]["canonical"]["reuse"]["symbol"],
              "theorem": first["batches"]["canonical"]["common_spec_theorem"]}]
    reuse.extend({"symbol": symbol, "theorem": theorem} for symbol, theorem in sorted(batch_b_proofs.items()))
    require(len(reuse) == 5, "first milestone reuse changed")
    reuse.extend({"symbol": pair["symbol"], "theorem": pair["downstream_theorem"]}
                 for pair in increment["diagnostic_predicates"]["compiler_pairs"] if pair["reuse_credit"])
    return reuse


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--matrix", type=Path, required=True, help="directory for new or existing pinned matrix builds")
    parser.add_argument("--reuse-builds", action="store_true")
    parser.add_argument("--legacy-clang", type=Path, required=True, help="the pinned pre-matrix Clang ELF")
    parser.add_argument("--first-milestone", action="store_true", help="stop after replaying frozen #6473")
    parser.add_argument("--out", type=Path, required=True, help="new directory for ledger and replay evidence")
    args = parser.parse_args()
    config = read(HERE / "baseline.json")
    require(config["revision"] == BASELINE, "incorrect baseline revision")
    baseline_inputs(config["inputs"])
    out = args.out.resolve()
    out.mkdir(parents=True)
    work = args.matrix.resolve()
    census = out / "census"
    fixture = read(FIXTURE / "fixture.json")
    python(FIXTURE / "replay.py", "--llvm", "llvm-objdump-19", work, census,
           *(["--reuse-builds"] if args.reuse_builds else []))
    clang = work / fixture["profiles"]["matrix-3.54.1-clang"]["path"]
    python(TOOLS / "sqlite-pure-leaf/check.py", "--clang", clang, "--matrix", work,
           "--census", census, "--out", out / "pure")
    run("bash", TOOLS / "sqlite-leaf-check/check.sh", clang)
    ledger = Ledger(out, config)
    pure_rows(ledger, work, census, out / "pure", fixture)
    dasl_rows(ledger, out / "dasl", out / "sqlite3.o")
    legacy_rows(ledger, out, args.legacy_clang.resolve())
    varint_rows(ledger, work, out, fixture)
    julian_row(ledger, out / "julian-day")
    result = ledger.result()
    old = "Silmaril.Elf.Corpus.SqliteNativeCompilers.StrLength"
    pairs = [
        pair(ledger, "sqlite3_str_length", ("corpus", "legacy-clang"), old + ".Thms", old + ".strLength_pair"),
        pair(ledger, "btreeParseCellPtrNoPayload", ("corpus", "matrix-3.54.1-gcc"), "MatrixReplay",
             "Silmaril.Elf.Corpus.SqliteOneByteVarint.Matrix.matrixFirstReturn"),
        pair(ledger, "sqlite3_libversion_number", ("corpus", "legacy-clang"),
             "Silmaril.Elf.Corpus.SqliteNativeCompilers.Thms",
             "Silmaril.Elf.Corpus.SqliteNativeCompilers.libversionNumber_pair"),
    ]
    require([(p["byte_distinct"], p["meaningful_stream_difference"]) for p in pairs] ==
            [(True, True), (True, False), (False, False)], "baseline pair comparison changed")
    result["comparisons"] = pairs
    result["baseline_lock"] = lock_view(result)
    expected = read(HERE / "expected.json")
    for profile, rows in result["baseline_lock"]["profiles"].items():
        require(expected["profiles"].get(profile) == rows, f"{profile}: baseline replay differs from expected.json")
    require(result["baseline_lock"] == expected, "baseline counts or dependent windows changed")
    result["negative_checks"] = changed_inputs(ledger, out, work, fixture)
    result["batches"] = replay_batches(ledger, out / "batches", work)
    milestone = read(HERE / "first-milestone.json")
    checkpoint = report_bytes(result)
    require(digest(checkpoint) == milestone["ledger_sha256"],
            "replayed first milestone differs from the #6473 hosted ledger")
    (out / "first-milestone.json").write_bytes(checkpoint)
    if args.first_milestone:
        (out / "disassembly.bin").unlink()
        return

    # Keep the original report (including census outcomes) intact while
    # building the unified coverage from independently replayed batch rows.
    ledger.rows = deepcopy(ledger.rows)
    promote(ledger, result["batches"], ("batch_a", "batch_b", "batch_c"))
    first = ledger.result()
    old_entries = linked_entries(first)
    old_names = set(first["totals"]["final_elf"]["name_list"])
    require((len(old_names), len(old_entries)) == (52, 347), "first milestone coverage changed")
    second = read(HERE / "second-milestone.json")
    additions = replay_increment(ledger, work, out / "batches", second["revision"])
    promote(ledger, additions, additions)
    combined = ledger.result()
    new_entries = linked_entries(combined)
    new_names = set(combined["totals"]["final_elf"]["name_list"])
    require(old_names < new_names and old_entries < new_entries
            and (len(new_names - old_names), len(new_entries - old_entries)) == (16, 32),
            "increment overlaps first milestone or has unexpected coverage")
    combined.update(
        schema=2,
        revision=second["revision"],
        first_milestone={**milestone, "totals": first["totals"]},
        baseline_lock=result["baseline_lock"],
        negative_checks=result["negative_checks"],
        comparisons=result["comparisons"],
        batches={**result["batches"], **additions},
        distinct_stream_reuse=reuse_pairs(result, additions),
    )
    (out / "disassembly.bin").unlink()
    checkpoint = report_bytes(combined)
    require(digest(checkpoint) == second["ledger_sha256"],
            "replayed second milestone differs from the #6505 hosted ledger")
    (out / "ledger.json").write_bytes(checkpoint)
    print(json.dumps(combined["totals"], indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
