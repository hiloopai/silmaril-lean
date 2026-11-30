#!/usr/bin/env python3
"""Reproduce the pinned SQLite function-only certificates."""

import argparse
from collections import Counter, defaultdict
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
TOOLS = Path(__file__).resolve().parent
LAKE = os.environ.get("LAKE", "lake")
GCC_ELF = ROOT / "corpus/elf/sqlite/x86_64/libsqlite3.so"

# These four symbols are in the file-backed RX PT_LOAD, with p_offset = p_vaddr
# in both pinned files. The offsets and sizes come from readelf -lW and -Ws.
FIXTURES = (
    ("sqlite3_libversion_number", 6, "⟨.constant 3054001, []⟩"),
    ("sqlite3_threadsafe", 6, "⟨.constant 1, []⟩"),
    ("sqlite3MemRoundup", 7, "⟨.addArg 7, [.andMask 248]⟩"),
    ("sqlite3_global_recover", 3, "⟨.zeroWithFlags, []⟩"),
)
PROFILES = {
    "gcc": (
        "fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8",
        (0x13820, 0x13830, 0xFF10, 0xE2CD0),
    ),
    "clang": (
        "9b61e3043068618f03016f856ac61f3ff2a5ecbf029864e6ab38934bf1804d37",
        (0x21B50, 0x21B60, 0xF8A80, 0x26FF0),
    ),
}
HEADER = """module

import Silmaril.X86.PureLeaf.Thms

open Silmaril.X86.PureLeaf

"""
TIMEOUT_PINS = TOOLS / "timeout-pins.json"
GPRS = tuple("rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split())
WRITE_REGS = ("eax", "ecx", "edx")
CONDS = tuple("o no b ae e ne be a s ns p np l ge le g".split())
FLAGS = ("unknown", "carry", "comparison")
ERRNO_SYMBOL = "sqliteErrorFromPosixError"
ERRNO_BODY_SHA = "659528a6f76d458237deb96181173018c0fae948a10a38c4fe36d8f438d1ecd3"
ERRNO_ENTRIES = {"matrix-3.54.1-clang": (349, 0x2D4F0), "diagnostic-clang": (566, 0x20830)}


def run(*command, env=None, capture=False):
    return subprocess.run(
        command, cwd=ROOT, check=True, env=env, text=True,
        stdout=subprocess.PIPE if capture else None,
    )


def lean(*args, env=None, capture=False):
    return run(LAKE, "env", "lean", "-DwarningAsError=true", *args, env=env, capture=capture)


def uint(value, bits):
    return type(value) is int and 0 <= value < (1 << bits)


def render_init(value):
    match value:
        case ["constant", n] if uint(n, 32):
            return f".constant {n}"
        case ["addArg", n] if uint(n, 32):
            return f".addArg {n}"
        case ["zeroWithFlags"]:
            return ".zeroWithFlags"
        case _:
            raise ValueError("invalid candidate initializer")


def render_op(value):
    match value:
        case ["set", init]:
            return f".set ({render_init(init)})"
        case ["andMask", n] if uint(n, 8):
            return f".andMask {n}"
        case _:
            raise ValueError("invalid candidate operation")


def render_program(value):
    # Candidate output is data. Only emit syntax for the enumerated IR constructors.
    match value:
        case {"first": init, "rest": list(rest)}:
            ops = ", ".join(map(render_op, rest))
            return f"⟨{render_init(init)}, [{ops}]⟩"
        case _:
            raise ValueError("invalid candidate program")


def extract(profile, artifact, out):
    raw = artifact.read_bytes()
    digest, offsets = PROFILES[profile]
    if hashlib.sha256(raw).hexdigest() != digest:
        raise SystemExit(f"{profile}: full ELF SHA-256 mismatch")

    for (symbol, size, expected), base in zip(FIXTURES, offsets, strict=True):
        # Take the exact symbol extent, including its RET and excluding alignment padding.
        body = list(raw[base : base + size])
        if len(body) != size:
            raise SystemExit(f"{profile} {symbol}: truncated file span")
        row = {
            "base": base,
            "entryOffset": 0,
            "abi": "sysv64",
            "relocationOffsets": [],
            "bytes": body,
        }
        label = f"{profile}_{symbol}"
        fixture = out / f"{label}.json"
        fixture.write_text(json.dumps(row) + "\n", encoding="utf-8")
        proposed = run(ROOT / ".lake/build/bin/sqlite-pure-propose", fixture, capture=True).stdout
        program = json.loads(proposed)
        candidate = render_program(program)
        (out / f"{label}.ir.json").write_text(proposed, encoding="utf-8")
        yield f"""private def {label}_object : FunctionObject := ⟨⟨{base}, {body}⟩, 0, .sysv64, []⟩
private def {label}_ir : Program := {candidate}
example : {label}_ir = {expected} := by decide +kernel
theorem {label} : Correct {label}_object {label}_ir := check_sound (by decide +kernel)

"""
    print(f"{profile} fixture slices generated from ELF SHA-256 {digest}", flush=True)


def replay(module, out):
    env = dict(os.environ, SILMARIL_REPLAY_MODULE=module)
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(out), env.get("LEAN_PATH")]))
    lean(ROOT / "tools/compiler-explorer/Replay.lean", env=env)


def enum(n, names):
    if type(n) is not int or not 0 <= n < len(names):
        raise ValueError("invalid candidate enum value")
    return f".{names[n]}"


def render_register_op(op):
    match op:
        case ["move32", dst, n] if uint(n, 32):
            return f".move32 {enum(dst, WRITE_REGS)} {n}"
        case ["copy32", dst, src]:
            return f".copy32 {enum(dst, WRITE_REGS)} {enum(src, GPRS)}"
        case ["move64", dst, n] if uint(n, 64):
            return f".move64 {enum(dst, WRITE_REGS)} {n}"
        case ["zero32", dst]:
            return f".zero32 {enum(dst, WRITE_REGS)}"
        case ["leaArg", n] if uint(n, 32):
            return f".leaArg {n}"
        case ["andMask", n] if uint(n, 8):
            return f".andMask {n}"
        case ["cmpImm8" | "cmp64Imm8" as tag, src, n] if uint(n, 8):
            return f".{tag} {enum(src, GPRS)} {n}"
        case ["selectGe32", dst, src]:
            return f".selectGe32 {enum(dst, WRITE_REGS)} {enum(src, GPRS)}"
        case ["moveRax64", n] if uint(n, 64):
            return f".moveRax64 {n}"
        case ["cmpReg64", left, right]:
            return f".cmpReg64 {enum(left, GPRS)} {enum(right, GPRS)}"
        case ["setAeAl"]:
            return ".setAeAl"
        case ["zeroExtendAl"]:
            return ".zeroExtendAl"
        case _:
            raise ValueError("invalid register operation")


def render_register_ops(ops):
    if not isinstance(ops, list):
        raise ValueError("expected a list of register operations")
    return "[" + ", ".join(map(render_register_op, ops)) + "]"


def render_cfg(nodes):
    def render_action(action):
        match action:
            case ["ret"]:
                return ".ret"
            case ["jump", target] if uint(target, 47):
                return f".jump {target}"
            case ["branch", cond, target] if uint(target, 47):
                return f".branch {enum(cond, CONDS)} {target}"
            case ["bitTest64", bits, index]:
                return f".op (.bitTest64 {enum(bits, GPRS)} {enum(index, GPRS)})"
            case _:
                return f".op (.registers ({render_register_op(action)}))"

    rendered = []
    for offset, length, rank, flags, action in nodes:
        if not (uint(offset, 47) and uint(length, 4) and uint(rank, 47)):
            raise ValueError("invalid candidate node")
        rendered.append(f"  ⟨{offset}, {length}, {rank}, {enum(flags, FLAGS)}, "
                        f"{render_action(action)}⟩")
    return "[\n" + ",\n".join(rendered) + "]"


def pinned_file(path, digest):
    raw = path.read_bytes()
    actual = hashlib.sha256(raw).hexdigest()
    if actual != digest:
        raise ValueError(f"{path}: expected SHA-256 {digest}, got {actual}")
    return raw


def slice_object(raw, row):
    offset, size = row["file_offset"], row["size"]
    if not 0 <= offset < offset + size <= len(raw) or not uint(row["address"], 47):
        raise ValueError(f"invalid ELF extent: {row}")
    body = raw[offset : offset + size]
    if hashlib.sha256(body).hexdigest() != row["body_sha256"]:
        raise ValueError(f"symbol body digest mismatch: {row}")
    return {
        "base": row["address"], "entryOffset": 0, "abi": "sysv64",
        "relocationOffsets": [], "bytes": list(body),
    }


def propose(path, obj, mode="--registers"):
    path.write_text(json.dumps(obj) + "\n", encoding="utf-8")
    return subprocess.run(
        [ROOT / ".lake/build/bin/sqlite-pure-propose", mode, path],
        text=True, capture_output=True, timeout=5, check=False,
    )


def register_certificate(label, obj, candidate):
    return f"""private def {label}_object : FunctionObject := ⟨⟨{obj["base"]}, {obj["bytes"]}⟩, 0, .sysv64, []⟩
private def {label}_ir : List RegisterOp := {candidate}
theorem {label} : RegisterCorrect {label}_object {label}_ir :=
  check_registers_sound (by decide +kernel)

"""


def check_module(out, module, source):
    path = out / f"{module}.lean"
    path.write_text(source, encoding="utf-8")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, [str(out), os.environ.get("LEAN_PATH")])))
    lean("--root", out, "-o", out / f"{module}.olean", path, env=env)
    replay(module, out)


def check_timeout(out, matrix, pins):
    lean("--root", TOOLS, "-o", out / "Timeout.olean", TOOLS / "Timeout.lean")
    replay("Timeout", out)
    source = HEADER.replace("import Silmaril.X86.PureLeaf.Thms", "import Timeout")
    source += "open Silmaril.Tools.SqlitePure\n\n"
    for profile, row in pins["profiles"].items():
        artifact = matrix / row["path"]
        macros = pinned_file(artifact.with_name("macros.txt"), row["macros_sha256"])
        if re.search(rb"^#define SQLITE_ENABLE_(SETLK_TIMEOUT|API_ARMOR)(?:\s|$)", macros, re.M):
            raise ValueError(f"{profile}: timeout or API armor is enabled")
        obj = slice_object(pinned_file(artifact, row["elf_sha256"]), row)
        label = profile.replace("-", "_").replace(".", "") + "_" + pins["symbol"]
        proposal = propose(out / f"{label}.json", obj)
        if proposal.returncode:
            raise ValueError(f"{profile}: {proposal.stderr.strip()}")
        candidate = render_register_ops(json.loads(proposal.stdout))
        (out / f"{label}.ir.json").write_text(proposal.stdout, encoding="utf-8")
        source += register_certificate(label, obj, candidate)
        source += f"""theorem {label}_timeout :
    ResultCorrect {label}_object (fun s => timeoutResult ((s.read .rsi).setWidth 32)) :=
  {label}.result (result := fun s => timeoutResult ((s.read .rsi).setWidth 32)) (by
    intro s
    by_cases h : ((s.read .rsi).setWidth 32).toInt < -1 <;>
      simp [{label}_ir, evalRegisterOps, RegisterOp.eval, WriteReg32.reg,
        timeout_cmp_ge, timeoutResult, h, -BitVec.toInt_setWidth])

"""
    for version in ("3504", "3541"):
        symbol = pins["symbol"]
        source += (f"example : matrix_{version}_gcc_{symbol}_ir ≠ "
                   f"matrix_{version}_clang_{symbol}_ir := by decide +kernel\n")
    check_module(out, "TimeoutFixtures", source)
    print(f"{len(pins['profiles'])} matched timeout objects replayed against the same signed i32 contract")


def check_census(out, matrix, census, pins):
    # Use the exact external fixture revision for the census denominator and artifact pins.
    fixture = run("git", "show", f"{pins['fixture_revision']}:tools/sqlite-pure-fixture/fixture.json",
                  capture=True).stdout
    if hashlib.sha256(fixture.encode()).hexdigest() != pins["fixture_sha256"]:
        raise ValueError("unexpected #5510 fixture metadata")
    entries, certificates, cached, acyclic = [], [], {}, []
    for profile, pin in json.loads(fixture)["profiles"].items():
        artifact = (ROOT if pin["vendored"] else matrix) / pin["path"]
        raw = pinned_file(artifact, pin["sha256"])
        report = json.loads((census / f"{profile}.json").read_text())
        rows = [row for row in report["symbols"] if row["category"] == "A"]
        if report["elf_sha256"] != pin["sha256"] or len(rows) != pin["counts"][2]:
            raise ValueError(f"{profile}: census differs from the pinned ELF digest or A row count")
        branches = [row for row in report["symbols"] if row["category"] == "B"]
        if len(branches) != pin["counts"][3]:
            raise ValueError(f"{profile}: census differs from the pinned B row count")
        acyclic.extend((profile, artifact, pin["sha256"], row, slice_object(raw, row))
                       for row in branches if "loop_bound" not in row)
        for row in rows:
            obj = slice_object(raw, row)
            body = bytes(obj["bytes"])
            name = f"census_{len(entries)}"
            entry = {k: row[k] for k in ("name", "address", "size", "file_offset", "body_sha256")}
            entry.update(profile=profile, elf_sha256=pin["sha256"])
            entries.append(entry)
            if body not in cached:
                cached[body] = propose(out / "CensusObject.json", obj)
            proposal = cached[body]
            if proposal.returncode:
                offset = re.search(r"at \+(\d+)", proposal.stderr)
                asm = next((i["asm"] for i in row["decode"]
                            if offset and i["offset"] == int(offset[1])), None)
                kind = "canonical decoder" if "noncanonical" in proposal.stderr else "unsupported form"
                entry.update(blocker=f"{kind}: {asm}" if asm else proposal.stderr.strip())
                continue
            candidate = render_register_ops(json.loads(proposal.stdout))
            certificates.append(register_certificate(name, obj, candidate))
            entry["certificate"] = name

    (out / "CensusObject.json").unlink(missing_ok=True)
    # The report is written only after every named certificate has replayed.
    check_module(out, "CensusFixtures", HEADER + "".join(certificates))
    accepted = [row for row in entries if "certificate" in row]
    bodies = {r["body_sha256"] for r in accepted}
    by_name = defaultdict(set)
    for row in accepted:
        by_name[row["name"]].add(row["body_sha256"])
    totals = {
        "attempted": len(entries),
        "accepted": len(accepted),
        "distinct_elf_extents": len({(r["elf_sha256"], r["address"], r["size"]) for r in accepted}),
        "distinct_bodies": len(bodies),
        "byte_identical_reuses": len(accepted) - len(bodies),
        "symbols_with_distinct_bodies": sorted(name for name, hashes in by_name.items() if len(hashes) > 1),
        "blockers": dict(Counter(row["blocker"] for row in entries if "blocker" in row)),
    }
    result = {"totals": totals, "rows": entries}
    (out / "census-summary.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(totals, indent=2), flush=True)

    check_cfg_census(out, acyclic)


def bind_errno(artifact, profile, row):
    index, address = ERRNO_ENTRIES[profile]
    if (row["index"], row["address"], row["file_offset"], row["size"], row["body_sha256"]) != (
        index, address, address, 52, ERRNO_BODY_SHA
    ):
        raise ValueError(f"{profile}: errno extent differs from the pinned evidence")
    symbols = run("readelf", "-Ws", artifact, capture=True).stdout.partition(
        "\nSymbol table '.symtab'"
    )[2]
    expected = rf"^\s*{index}:\s+0*{address:x}\s+52\s+FUNC\s+LOCAL\s+DEFAULT\s+\d+\s+{ERRNO_SYMBOL}$"
    if not re.search(expected, symbols, re.M):
        raise ValueError(f"{profile}: local errno entry is missing from the ELF symbol table")
    segments = run("readelf", "-Wl", artifact, capture=True).stdout.splitlines()
    for line in segments:
        fields = line.split()
        if fields and fields[0] == "LOAD" and fields[6:-1] == ["R", "E"]:
            offset, base, _, size = (int(x, 16) for x in fields[1:5])
            if base <= address and address + row["size"] <= base + size:
                if offset + address - base == row["file_offset"]:
                    return
    raise ValueError(f"{profile}: errno extent is outside the file-backed RX mapping")


def check_cfg_census(out, rows):
    # Lean checks the value lemma at build time. Replay below checks its two exact-byte instances.
    lean("--root", TOOLS, "-o", out / "PosixError.olean", TOOLS / "PosixError.lean")
    source = """module

import PosixError

open Silmaril.X86.PureLeaf
open Silmaril.Tools.SqlitePure

"""
    entries, seen, cached = [], set(), {}
    for profile, artifact, digest, row, obj in rows:
        label = f"cfg_{len(entries)}"
        entry = {key: row[key] for key in ("name", "address", "size", "file_offset", "body_sha256")}
        entry.update(profile=profile, elf_sha256=digest)
        entries.append(entry)
        is_errno = profile in ERRNO_ENTRIES and row["name"] == ERRNO_SYMBOL
        if is_errno:
            # Host-side artifact binding: exact #5510 ELF and executable slice, plus the ELF symbol.
            bind_errno(artifact, profile, row)
            seen.add(profile)
        body = bytes(obj["bytes"])
        if body not in cached:
            cached[body] = propose(out / "CfgCensusObject.json", obj, "--cfg")
        proposal = cached[body]
        if proposal.returncode:
            if is_errno:
                raise ValueError(f"{profile}: expected errno certificate: {proposal.stderr.strip()}")
            offset = re.search(r"at \+(\d+)", proposal.stderr)
            asm = next((i["asm"] for i in row["decode"]
                        if offset and i["offset"] == int(offset[1])), None)
            entry.update(blocker=asm or proposal.stderr.strip())
            continue
        candidate = render_cfg(json.loads(proposal.stdout))
        entry["certificate"] = label
        if is_errno:
            (out / f"{label}.json").write_text(json.dumps(obj) + "\n", encoding="utf-8")
            (out / f"{label}.ir.json").write_text(proposal.stdout, encoding="utf-8")
        source += f"""-- Kernel body check on the extracted bytes. EntryMapped and CallReady bind the runtime state.
private def {label}_object : FunctionObject := ⟨⟨{obj["base"]}, {obj["bytes"]}⟩, 0, .sysv64, []⟩
private def {label}_ir : CFG.Program := {candidate}
theorem {label} : CFG.Correct {label}_object {label}_ir :=
  CFG.check_sound (by decide +kernel)

"""
        if is_errno:
            source += f"""theorem {label}_errno :
    CFG.ResultCorrect {label}_object (fun s => posixErrorResult ((s.read .rdi).setWidth 32)) :=
  {label}.result (by
    have same : {label}_ir = posixErrorIR := by decide +kernel
    rw [same]
    exact posixErrorValue)

"""
    if seen != ERRNO_ENTRIES.keys():
        raise ValueError("missing Clang errno entries in the pinned census")
    (out / "CfgCensusObject.json").unlink()
    check_module(out, "CfgCensusFixtures", source)
    accepted = [row for row in entries if "certificate" in row]
    totals = {
        "attempted": len(entries),
        "attempted_distinct_bodies": len(cached),
        "accepted": len(accepted),
        "accepted_distinct_bodies": len({row["body_sha256"] for row in accepted}),
        "errno_extents": len(seen),
    }
    (out / "cfg-census-summary.json").write_text(json.dumps({"totals": totals, "rows": entries},
                                                           indent=2) + "\n", encoding="utf-8")
    print(f"acyclic census: {json.dumps(totals)}", flush=True)


def check(out, clang, matrix, census):
    out.mkdir(parents=True, exist_ok=True)
    run(LAKE, "build", "--wfail", "+Silmaril.X86.PureLeaf.Thms", "+Silmaril.X86.PureLeaf.CFG.Thms", "sqlite-pure-propose")
    lean("--root", TOOLS, "-o", out / "Checks.olean", TOOLS / "Checks.lean")
    profiles = [("gcc", GCC_ELF)]
    if clang:
        profiles.append(("clang", clang))
    source = out / "CampaignFixtures.lean"
    source.write_text(
        HEADER + "".join(term for name, artifact in profiles for term in extract(name, artifact, out)),
        encoding="utf-8",
    )
    lean("--root", out, "-o", out / "CampaignFixtures.olean", source)
    replay("Silmaril.Proofs.X86.PureLeaf.Sound", out)
    replay("Silmaril.Proofs.X86.PureLeaf.CFG", out)
    replay("Checks", out)
    replay("CampaignFixtures", out)
    print(f"{len(profiles) * len(FIXTURES)} SQLite certificates checked and replayed")
    if matrix:
        pins = json.loads(TIMEOUT_PINS.read_text())
        check_timeout(out, matrix, pins)
        if census:
            check_census(out, matrix, census, pins)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clang", type=Path, help="also replay the pinned matrix Clang -O2 ELF")
    parser.add_argument("--matrix", type=Path, help="replay the four timeout objects from the #5510 build tree")
    parser.add_argument("--census", type=Path, help="check Category A and acyclic B rows from this #5510 replay directory")
    parser.add_argument("--out", type=Path, help="retain the extracted JSON and Lean fixtures")
    args = parser.parse_args()
    if args.census and not args.matrix:
        parser.error("--census requires --matrix")
    if args.out:
        check(args.out.resolve(), args.clang, args.matrix, args.census)
    else:
        with tempfile.TemporaryDirectory(prefix="sqlite-pure-leaf-") as scratch:
            check(Path(scratch), args.clang, args.matrix, args.census)


if __name__ == "__main__":
    main()
