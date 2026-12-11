#!/usr/bin/env python3
"""Match selected directive sites with the existing two-kernel Maybe export."""

import argparse
import hashlib
import os
from pathlib import Path
import tempfile

from check import HERE, ROOT, URL, fetch, run
from emitted import replace_once
from emitted_structural import MODULES, hol4, isabelle
from structural_native import HOL_REV, ISA_REV, emit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, nargs="?", help="local Lem repository to fetch the pin from")
    parser.add_argument("--hol4", type=Path, required=True, help="built HOL4 checkout")
    args = parser.parse_args()
    hol = args.hol4.resolve()
    if run("git", "rev-parse", "HEAD", cwd=hol, text=True).strip() != HOL_REV:
        raise SystemExit("expected pinned HOL4")
    if run("isabelle", "version", "-i", text=True).strip() != ISA_REV:
        raise SystemExit("expected Isabelle2026 on PATH")
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Directives.Readback.Tests")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, str(args.repository.resolve()) if args.repository else URL)
        run("make", "bin/lem", cwd=src)
        logical = (HERE / "library/numbers/Logical.lean").relative_to(ROOT)
        (work / logical.parent).mkdir(parents=True)
        run("lake", "env", "lean", "-DwarningAsError=true", "-o", work / logical.with_suffix(".olean"), logical)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, [tmp, os.getenv("LEAN_PATH")])))
        for profile, flag in [("hol", "-hol"), ("isabelle", "-isa")]:
            out = work / profile
            out.mkdir()
            emit(src, out, flag, MODULES, "auto")
            rows = hol4(out, hol, replace_once) if profile == "hol" else isabelle(out)
            fields = out / "all"
            fields.write_text("\n".join(rows) + "\n")
            print(profile, hashlib.sha256(fields.read_bytes()).hexdigest(), flush=True)
            print(run("lake", "env", "lean", "-DwarningAsError=true", "--run",
                      HERE / "directives/Readback.lean", profile, src, fields, env=env, text=True).strip())


if __name__ == "__main__":
    main()
