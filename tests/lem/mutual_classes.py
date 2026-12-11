#!/usr/bin/env python3
"""Compare the checked recursive class examples with the three pinned printers."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from check import HERE, REV, ROOT, run
from structural_native import HOL_REV, ISA_REV

BASE = ROOT / "Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Qualified/Residual"
CLIENT = HERE / "classes/residual"


def cases():
    for name, path in [("unsigned", "Example"), ("signed", "Example"),
                       ("source", "Probe/Defs"), ("changed", "Probe/Defs"),
                       ("singleton", "Tests"), ("called", "Tests"), ("noLive", "Tests")]:
        pattern = rf'def {name} := lem_files% \["(\w+\.lem)" =>\s+"([^"\\]+)"\]'
        (filename, source), = re.findall(pattern, (BASE / (path + ".lean")).read_text())
        yield name, filename, source


def failure(cwd, expected, *cmd):
    result = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if not result.returncode or expected not in result.stdout + result.stderr:
        raise RuntimeError(f"{cmd[0]} did not report {expected} in {cwd.name}")


def printers(lem, work):
    for name, filename, source in cases():
        folder = work / name
        folder.mkdir()
        (folder / filename).write_text(source)
        stem = Path(filename).stem
        print(name, sha256(source.encode()).hexdigest())
        for target, artifact, yes, no in [
            ("hol", stem + "Script.sml", "T", "F"),
            ("isa", stem.capitalize() + ".thy", "True", "False"),
            ("ocaml", stem + ".ml", "true", "false"),
        ]:
            args = [lem, "-wl", "err", "-auxiliary_level", "none", "-" + target, filename]
            if name == "changed":
                failure(folder, "unsatisfied type class constraint:\n    (Probe.Test 'b)", *args)
                continue
            run(*args, cwd=folder)
            text = " ".join((folder / artifact).read_text().split())
            want = []
            if name == "source":
                a, b = "dict_Probe_Test_a", "dict_Probe_Test_b"
                want = [f"then narrow {a} {no} x", f"else wide {b} {a} {yes} x y",
                        f"else narrow {a} {yes} x"]
            if name in ("signed", "unsigned", "called"):
                for callee, extra in [("first", "D"), ("second", "E")]:
                    slots = "dict_Casefile_C_a"
                    if name == "signed":
                        slots += f" dict_Casefile_{extra}_a"
                    if name == "called":
                        slots += " dict_Casefile_D_a"
                    want.append(f"else {callee} {slots} {yes} x")
            if any(call not in text for call in want):
                raise RuntimeError(f"{name}: unexpected {target} call")
    print("All three printers accepted six inputs and rejected the changed probe.")


def native(work):
    hol = Path(os.environ["HOLDIR"]).resolve()
    if run("git", "rev-parse", "HEAD", cwd=hol, text=True).strip() != HOL_REV:
        raise SystemExit(f"Expected HOL4 {HOL_REV}")
    if run("isabelle", "version", "-i", text=True).strip() != ISA_REV:
        raise SystemExit(f"Expected Isabelle {ISA_REV}")
    build = ["isabelle", "build", "-o", "threads=2", "-D", "."]
    make = hol / "bin/Holmake"
    bad = work / "signed"
    (bad / "ROOT").write_text("session ResidualSigned = HOL + theories Casefile\n")
    failure(bad, 'Variable "dict_Casefile_E_a" occurs on right hand side only', *build)
    failure(bad, "Definition is schematic", make)
    failure(bad, "Unbound value", "ocamlc", "-c", "casefile.ml")
    print("All three native backends rejected the incomparable example.")

    probe = work / "source"
    for path in ("Verified.thy", "client.ml"):
        shutil.copy(CLIENT / path, probe)
    (probe / "ROOT").write_text("session ResidualProbe = HOL + theories Verified\n")
    run(*build, cwd=probe)
    run("ocamlc", "-o", "eval", "probe.ml", "client.ml", cwd=probe)
    print(run(probe / "eval", cwd=probe, text=True).strip())

    # Preserve the raw output and check its failure before changing only
    # the version-specific flag API in a fresh directory.
    failure(probe, "bflag", make)
    compat = work / "compat"
    compat.mkdir()
    text = (probe / "probeScript.sml").read_text()
    old = "Lib.with_flag (computeLib.auto_import_definitions, false)"
    if text.count(old) != 1:
        raise SystemExit("Unexpected HOL4 definition saving command")
    (compat / "probeScript.sml").write_text(
        text.replace(old, "HOLFlags.with_bflags [(computeLib.auto_import_definitions, false)]"))
    shutil.copy(CLIENT / "VerifiedScript.sml", compat)
    run(make, "VerifiedTheory.uo", cwd=compat)
    print(f"Isabelle {ISA_REV} and HOL4 {HOL_REV} (flag adaptation) proved both results.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lem", type=Path, help="built checkout of pinned Lem")
    parser.add_argument("--native", action="store_true", help="also check Isabelle, HOL4 and OCaml")
    args = parser.parse_args()
    pin = args.lem.resolve()
    if run("git", "rev-parse", "HEAD", cwd=pin, text=True).strip() != REV:
        raise SystemExit(f"Expected Lem {REV}")
    run("git", "diff", "--quiet", "HEAD", "--", "src", cwd=pin)
    with tempfile.TemporaryDirectory() as folder:
        printers(pin / "bin/lem", Path(folder))
        if args.native:
            native(Path(folder))


if __name__ == "__main__":
    main()
