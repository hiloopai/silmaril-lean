#!/usr/bin/env python3
"""Replay the two Cmm set printers using the pinned Lem compiler and HOL4."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from check import HERE, REV, ROOT, URL, fetch, run
from structural_native import HOL_REV

CMM = "dfebe2d30d2526ee4d40837d45123fa2b8fe2117ce5e49abd93dfac0068f71a0"
HOL = "245184a3c1143b9f559e8266f35478852bba6c7e3c76de4e569a748becdd8ea2"
ISA = "9f41ac42b987b52bbc418200d41b184d3fe3d25ca17fb5c35e831c9abb632764"


def pinned(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"unexpected bytes in {path.name}")
    return data


def emit(src, out):
    cpp = src / "examples/cpp"
    raw = pinned(cpp / "cmm.lem", CMM)
    sites = b"".join(raw.splitlines(keepends=True)[146:153])
    proof = ROOT / "Silmaril/Logic/Lem/Directives/Cmm/Examples.lean"
    if proof.read_bytes().count(b'"cmm.lem" => "' + sites + b'"') != 1:
        raise ValueError("the Lean fixture differs from Cmm lines 147–153")

    env = dict(os.environ, LEMLIB=str(src / "library"))
    run("make", "-C", "library", "hol-libs", cwd=src, env=env)
    for path in (src / "hol-lib").glob("*Script.sml"):
        shutil.copy(path, out)
    cmd = [src / "lem", "-wl", "ign", "-auxiliary_level", "none", "-outdir", out]
    run(*cmd, "-hol", "cmm.lem", cwd=cpp, env=env)
    pinned(out / "cmmScript.sml", HOL)

    result = subprocess.run([*cmd, "-isa", "cmm.lem"], cwd=cpp, env=env, capture_output=True)
    if (result.returncode != 1 or b"line 142," not in result.stderr
            or b"cannot generate code for unrestricted set comprehension" not in result.stderr):
        raise ValueError("unexpected Isabelle result on the complete Cmm source")
    (out / "cmm.lem").write_bytes(b"open import Pervasives\n" + sites)
    run(*cmd, "-isa", "cmm.lem", cwd=out, env=env)
    pinned(out / "Cmm.thy", ISA)
    print(f"Lem {REV}: full HOL4 output, Isabelle rejection at line 142 and focused Isabelle stubs verified.")


def replay(out, hol):
    # Port only the dynamic flag API. This occurs once in Cmm, on apply_tree.
    before = b"Lib.with_flag (computeLib.auto_import_definitions, false)"
    after = b"HOLFlags.with_bflags [(computeLib.auto_import_definitions, false)]"
    for path in out.glob("*Script.sml"):
        data = path.read_bytes()
        if before in data:
            path.write_bytes(data.replace(before, after))
    shutil.copy(HERE / "directives/cmmPrintersScript.sml", out)
    subprocess.run([hol / "bin/Holmake", "-j", "4", "cmmPrintersTheory.uo"], cwd=out, check=True)
    print(f"HOL4 {HOL_REV}: checked both qualified constants and the exported Cmm laws and counterexamples.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="local Lem Git repository")
    parser.add_argument("--hol4", required=True, type=Path, help="built HOL4 checkout")
    args = parser.parse_args()
    hol = args.hol4.resolve()
    if run("git", "rev-parse", "HEAD", cwd=hol, text=True).strip() != HOL_REV:
        raise SystemExit("expected the pinned HOL4 checkout")
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Directives.Cmm.Tests")
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        src = fetch(work, str(args.repo.resolve()) if args.repo else URL)
        out = work / "out"
        out.mkdir()
        emit(src, out)
        replay(out, hol)


if __name__ == "__main__":
    main()
