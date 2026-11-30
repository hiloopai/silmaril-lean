#!/usr/bin/env python3
"""Reproduce the pinned SQLite function-only certificates."""

import argparse
import hashlib
import json
import os
from pathlib import Path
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


def check(out, clang):
    out.mkdir(parents=True, exist_ok=True)
    run(LAKE, "build", "--wfail", "+Silmaril.X86.PureLeaf.Thms", "sqlite-pure-propose")
    lean(TOOLS / "Checks.lean")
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
    replay("CampaignFixtures", out)
    print(f"{len(profiles) * len(FIXTURES)} SQLite certificates checked and replayed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clang", type=Path, help="also replay the pinned matrix Clang -O2 ELF")
    parser.add_argument("--out", type=Path, help="retain the extracted JSON and Lean fixtures")
    args = parser.parse_args()
    if args.out:
        check(args.out.resolve(), args.clang)
    else:
        with tempfile.TemporaryDirectory(prefix="sqlite-pure-leaf-") as scratch:
            check(Path(scratch), args.clang)


if __name__ == "__main__":
    main()
