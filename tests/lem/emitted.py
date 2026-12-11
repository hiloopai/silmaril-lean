#!/usr/bin/env python3
"""Check resolved terms from two pinned Lem targets against the Lean certificates."""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

from check import HERE, REV, URL, fetch, run
from structural_native import HOL_REV, ISA_REV
import emitted_structural

TEMPLATES = HERE / "emitted"
CURRY_MODES = {"curry", "reversed", "complete"}


def lean(*args):
    run("lake", "env", "lean", "-DwarningAsError=true", "--run", TEMPLATES / "Check.lean", *args)


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise SystemExit(f"expected one occurrence of {old!r}")
    return text.replace(old, new)


def hol4(hol, out, mode):
    make = hol / "bin/Holmake"
    if mode == "prefix":
        result = subprocess.run([make, "clientTheory.uo"], cwd=out, capture_output=True, text=True)
        if result.returncode == 0 or "Free variables (::)" not in result.stdout + result.stderr:
            raise SystemExit("expected rejection of prefix (::)")
        print("HOL4 rejected prefix (::)", flush=True)
        return
    # Keep the definitions, label and assertion quotation unchanged.
    # Install a checked proof in place of the upstream testing library.
    example = "curry" if mode in CURRY_MODES else "lists"
    code = (TEMPLATES / "observe.sml").read_text() + (TEMPLATES / f"{example}.sml").read_text()
    if mode == "swapped":
        code = replace_once(code, "= [T; F]", "= [F; T]")
    path = out / "clientAuxiliaryScript.sml"
    text = replace_once(path.read_text(), "open lemLib;", "")
    start = 'val _ = new_theory "clientAuxiliary"'
    text = replace_once(text, start, start + "\n" + code)
    text = replace_once(text, "val _ = export_theory()", "val _ = TextIO.closeOut out\nval _ = export_theory()")
    path.write_text(text)
    include = ["-I", hol / "src/sort"] if mode == "complete" else []
    run(make, *include, "clientAuxiliaryTheory.uo", cwd=out)


def isabelle(out, mode):
    theory = "ObserveCurry" if mode in CURRY_MODES else "Observe"
    code = (TEMPLATES / f"{theory}.thy").read_text()
    (out / "Readback.ML").write_bytes((TEMPLATES / "Readback.ML").read_bytes())
    if mode == "swapped":
        code = replace_once(code, "= [True, False]", "= [False, True]")
    (out / f"{theory}.thy").write_text(code)
    (out / "ROOT").write_text(f"session LemEmitted = HOL +\n  theories ClientAuxiliary {theory}\n")
    run("isabelle", "build", "-c", "-o", "quick_and_dirty=false", "-o", "skip_proofs=false", "-D", out)


def full_link(target, work, rows):
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(work), env.get("LEAN_PATH")]))
    result = run("lake", "env", "lean", "-DwarningAsError=true", "--run", TEMPLATES / "Full.lean",
                 target, work, rows, env=env, text=True)
    print(result.strip(), flush=True)


def check(src, work, hol, isa):
    (work / "library").mkdir()
    lean("source", "lists", work)
    pin = (src / "library/list.lem").read_bytes().splitlines(keepends=True)
    selected = (work / "library/list.lem").read_bytes().splitlines(keepends=True)
    for lo, hi in [(13, 14), (33, 40)]:
        if (selected[lo:hi] != pin[lo:hi] or
                sum(map(len, selected[:lo])) != sum(map(len, pin[:lo]))):
            raise SystemExit("incorrect located List declarations")

    libraries = ["library/list.lem"]
    for mode in ("original", "swapped", "prefix", "curry", "reversed", "complete"):
        if mode == "curry":
            lean("source", "curry", work)
            libraries = ["library/basic_classes.lem", "library/function.lem"]
            for library, start, stop in [(libraries[0], 54, 60), (libraries[1], 73, 75)]:
                lines = (src / library).read_bytes().splitlines(keepends=True)
                if (work / library).read_bytes() != lines[6] + b"".join(lines[start:stop]):
                    raise SystemExit(f"incorrect {library} projection")
        if mode == "complete":
            libraries = ["library/bool.lem", "library/basic_classes.lem", "library/function.lem"]
            for library in libraries:
                (work / library).write_bytes((src / library).read_bytes())
            logical = Path("tests/lem/library/numbers/Logical.lean")
            (work / logical.parent).mkdir(parents=True)
            run("lake", "env", "lean", "-DwarningAsError=true", "-o", work / logical.with_suffix(".olean"), logical)
        if mode == "prefix":
            client = work / "client.lem"
            client.write_text(replace_once(client.read_text(), "a :: (b :: xs)", "List.cons a (List.cons b xs)"))
        for target, flag, path, infix in [
            ("hol", "-hol", "clientScript.sml", "::"), ("isabelle", "-isa", "Client.thy", "#")
        ]:
            if not (hol if target == "hol" else isa):
                continue
            out = work / (target + "_" + mode)
            out.mkdir()
            lem = [src / "bin/lem", flag, "-wl", "ign", "-outdir", out]
            env = dict(os.environ, LEMLIB="library")
            if mode == "complete":
                # Generate the complete libraries and only the client's auxiliary claims.
                run(*lem, "-auxiliary_level", "none", *libraries, cwd=work, env=env)
                inputs = ["-lib", "LemEmitted=library", "client.lem"]
            else:
                inputs = [*libraries, "client.lem"]
            run(*lem, "-auxiliary_level", "all", *inputs, cwd=work, env=env)
            if mode == "swapped":
                file = out / path
                file.write_text(replace_once(file.read_text(), f"a {infix} (b {infix} xs)",
                                             f"b {infix} (a {infix} xs)"))
            if mode == "reversed":
                pair = "(T, F)" if target == "hol" else "(True, False)"
                file = out / path
                file.write_text(replace_once(file.read_text(), f"p = {pair}", f"{pair} = p"))
            for file in sorted(out.iterdir()):
                print(mode, file.name, hashlib.sha256(file.read_bytes()).hexdigest(), flush=True)
            if target == "hol":
                hol4(hol, out, mode)
                if mode == "prefix":
                    continue
            else:
                isabelle(out, mode)
            rows = out / "readback"
            lean(target, "curry" if mode == "complete" else mode, rows)
            if mode == "complete":
                full_link(target, work, rows)
            outcome = "rejected permutation" if mode in ("swapped", "reversed") else "accepted"
            print(target, mode, outcome, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, nargs="?", help="local Lem repository to fetch the pin from")
    parser.add_argument("--hol4", type=Path, help="built HOL4 checkout")
    parser.add_argument("--isabelle", action="store_true", help="use Isabelle2026 on PATH")
    parser.add_argument("--kernel-bool", action="store_true", help="also certify all original Bool readbacks in Lean")
    parser.add_argument("--kernel-maybe", action="store_true", help="kernel check the full four-file comparison and all 58 obligations")
    parser.add_argument("--jobs", type=int, default=1, help="maximum concurrent Lean checks for --kernel-maybe")
    parser.add_argument("--out", type=Path, help="retain the checked --kernel-maybe modules in a new directory")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.out and (not args.kernel_maybe or args.out.exists()):
        parser.error("--out requires --kernel-maybe and a new directory")
    if not (args.hol4 or args.isabelle):
        parser.error("choose --hol4, --isabelle or both")
    hol = args.hol4 and args.hol4.resolve()
    if hol and run("git", "rev-parse", "HEAD", cwd=hol, text=True).strip() != HOL_REV:
        raise SystemExit("expected pinned HOL4")
    if args.isabelle and run("isabelle", "version", "-i", text=True).strip() != ISA_REV:
        raise SystemExit("expected Isabelle2026")
    print(f"Lem {REV}, HOL4 {HOL_REV}, Isabelle {ISA_REV}", flush=True)
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Audits")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, str(args.repository.resolve()) if args.repository else URL)
        run("make", "bin/lem", cwd=src)
        check(src, work, hol, args.isabelle)
        emitted_structural.check(src, work, hol, args.isabelle, args.kernel_bool, replace_once,
                                 args.kernel_maybe, args.jobs, args.out)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as e:
        if e.stdout:
            print(e.stdout.decode() if isinstance(e.stdout, bytes) else e.stdout)
        raise
