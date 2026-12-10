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

TEMPLATES = HERE / "emitted"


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
    code = (TEMPLATES / "observe.sml").read_text()
    if mode == "swapped":
        code = replace_once(code, "= [T; F]", "= [F; T]")
    path = out / "clientAuxiliaryScript.sml"
    text = replace_once(path.read_text(), "open lemLib;", "")
    start = 'val _ = new_theory "clientAuxiliary"'
    text = replace_once(text, start, start + "\n" + code)
    text = replace_once(text, "val _ = export_theory()", "val _ = TextIO.closeOut out\nval _ = export_theory()")
    path.write_text(text)
    run(make, "clientAuxiliaryTheory.uo", cwd=out)
    lean("hol", mode, out / "readback")


def isabelle(out, mode):
    code = (TEMPLATES / "Observe.thy").read_text()
    if mode == "swapped":
        code = replace_once(code, "= [True, False]", "= [False, True]")
    (out / "Observe.thy").write_text(code)
    (out / "ROOT").write_text("session LemEmitted = HOL +\n  theories ClientAuxiliary Observe\n")
    run("isabelle", "build", "-c", "-o", "quick_and_dirty=false", "-o", "skip_proofs=false", "-D", out)
    lean("isabelle", mode, out / "readback")


def check(src, work, hol, isa):
    (work / "library").mkdir()
    lean("source", work)
    pin = (src / "library/list.lem").read_bytes().splitlines(keepends=True)
    selected = (work / "library/list.lem").read_bytes().splitlines(keepends=True)
    for lo, hi in [(13, 14), (33, 40)]:
        if (selected[lo:hi] != pin[lo:hi] or
                sum(map(len, selected[:lo])) != sum(map(len, pin[:lo]))):
            raise SystemExit("incorrect located List declarations")

    for mode in ("original", "swapped", "prefix"):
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
            run(src / "bin/lem", flag, "-wl", "ign", "-auxiliary_level", "all", "-outdir", out,
                "library/list.lem", "client.lem", cwd=work, env=dict(os.environ, LEMLIB="library"))
            if mode == "swapped":
                file = out / path
                file.write_text(replace_once(file.read_text(), f"a {infix} (b {infix} xs)",
                                             f"b {infix} (a {infix} xs)"))
            for file in sorted(out.iterdir()):
                print(mode, file.name, hashlib.sha256(file.read_bytes()).hexdigest(), flush=True)
            if target == "hol":
                hol4(hol, out, mode)
            else:
                isabelle(out, mode)
            if (out / "readback").is_file():
                outcome = "rejected permutation" if mode == "swapped" else "accepted"
                print(target, mode, outcome, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, nargs="?", help="local Lem repository to fetch the pin from")
    parser.add_argument("--hol4", type=Path, help="built HOL4 checkout")
    parser.add_argument("--isabelle", action="store_true", help="use Isabelle2026 on PATH")
    args = parser.parse_args()
    if not (args.hol4 or args.isabelle):
        parser.error("choose --hol4, --isabelle or both")
    hol = args.hol4 and args.hol4.resolve()
    if hol and run("git", "rev-parse", "HEAD", cwd=hol, text=True).strip() != HOL_REV:
        raise SystemExit("expected pinned HOL4")
    if args.isabelle and run("isabelle", "version", "-i", text=True).strip() != ISA_REV:
        raise SystemExit("expected Isabelle2026")
    print(f"Lem {REV}, HOL4 {HOL_REV}, Isabelle {ISA_REV}", flush=True)
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Source")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, str(args.repository.resolve()) if args.repository else URL)
        run("make", "bin/lem", cwd=src)
        check(src, work, hol, args.isabelle)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as e:
        if e.stdout:
            print(e.stdout.decode() if isinstance(e.stdout, bytes) else e.stdout)
        raise
