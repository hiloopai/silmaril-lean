#!/usr/bin/env python3
"""Match selected directive sites with the existing two-kernel Maybe export."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from check import HERE, ROOT, URL, fetch, run
from emitted import replace_once
from emitted_structural import MODULES, hol4, isabelle
from structural_native import HOL_REV, ISA_REV, emit


TEMPLATES = HERE / "directives"


def observe(out, target, hol):
    """Inspect the signature in the context that elaborated the assertions."""
    if target == "hol":
        path = out / "lem_maybeAuxiliaryScript.sml"
        export = "val _ = export_theory()"
        probe = (TEMPLATES / "signature.sml").read_text()
        path.write_text(replace_once(path.read_text(), export, probe + "\n" + export))
        return hol4(out, hol, replace_once)
    rows = isabelle(out)
    # Use the same theory and session, without changing generated theory text.
    shutil.copyfile(TEMPLATES / "Signature.thy", out / "Signature.thy")
    root = out / "ROOT"
    root.write_text(replace_once(root.read_text(), "theories Claims", "theories Claims Signature"))
    run("isabelle", "build", "-c", "-o", "quick_and_dirty=false", "-o", "skip_proofs=false", "-D", out)
    if rows != (out / "readback").read_text().splitlines():
        raise ValueError("propositions changed when reading the signature")
    return rows


def kernel_sites(src, out, target, paired):
    """Reuse the expensive parse and proposition proofs, checking the new literals."""
    from shallow.maybe import HASHES, quote

    def literal(name):
        return json.dumps([line.split(" ") for line in (out / name).read_text().splitlines()])

    if (out / "all").read_bytes() != (paired / target / "all").read_bytes():
        raise ValueError("paired replay used different native claim fields")
    sources = ", ".join(f'("{name}.lem", {quote(src / "library", name, HASHES[name])})'
                        for name in MODULES)
    (out / "NativeQuery.lean").write_text(f"""module
public import Consumers
@[expose] public section
namespace NativeFields
open Silmaril.Logic.Lem Standard.VerifiedTargets.Emitted.Paired
def probes : List (List String) := {literal("signature")}
theorem sameTarget : target = .{target} := rfl
theorem sameClaims : booleans ++ ordering ++ options = {literal("all")} := rfl
theorem sameLink : Standard.linkSources target [{sources}] (some Standard.fullPredicates) = .ok client :=
  Shallow.MaybeClaims.Whole.replay target selected
end NativeFields
""")
    dirs = [out, paired / target, paired / "source"]
    search = os.pathsep.join(map(str, dirs))
    env = dict(os.environ, LEAN_PATH=search)
    model = "HOL4Sites" if target == "hol" else "IsabelleSites"
    for name in ["NativeQuery", "QueryRows", "SiteLinks", "LinkedSites", model]:
        print(f"{target} checking {name}", flush=True)
        path = out / (name + ".lean")
        if name != "NativeQuery":
            shutil.copyfile(TEMPLATES / path.name, path)
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                        "-s", "524288", f"--root={out}", "-o", path.with_suffix(".olean"), path],
                       check=True, cwd=ROOT, env=env)
    print(f"{target} kernel checked original directives, imported instances and joint claim batch", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, nargs="?", help="local Lem repository to fetch the pin from")
    parser.add_argument("--hol4", type=Path, required=True, help="built HOL4 checkout")
    parser.add_argument("--paired", type=Path, help="local proof directory from emitted.py --kernel-maybe --out")
    parser.add_argument("--out", type=Path, help="retain readbacks and additional Lean sources in a new directory")
    args = parser.parse_args()
    if args.out and args.out.exists():
        parser.error("--out requires a new directory")
    hol = args.hol4.resolve()
    if run("git", "rev-parse", "HEAD", cwd=hol, text=True).strip() != HOL_REV:
        raise SystemExit("expected pinned HOL4")
    if run("isabelle", "version", "-i", text=True).strip() != ISA_REV:
        raise SystemExit("expected Isabelle2026 on PATH")
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Directives.Readback.Tests",
        "+Silmaril.Logic.Lem.Directives.Readback.Provenance.Tests")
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
            rows = observe(out, profile, hol)
            fields = out / "all"
            fields.write_text("\n".join(rows) + "\n")
            signature = out / "signature"
            for item in (fields, signature):
                print(profile, item.name, hashlib.sha256(item.read_bytes()).hexdigest(), flush=True)
            subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                            TEMPLATES / "Readback.lean", profile, src, fields, signature],
                           check=True, cwd=ROOT, env=env)
            if args.paired:
                kernel_sites(src, out, profile, args.paired.resolve())
            if args.out:
                dest = args.out / profile
                dest.mkdir(parents=True)
                for item in [fields, signature, *out.glob("*.lean")]:
                    shutil.copyfile(item, dest / item.name)


if __name__ == "__main__":
    main()
