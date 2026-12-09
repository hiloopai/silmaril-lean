#!/usr/bin/env python3
"""Attest the pinned integer standard modules and check source denotations."""

import os
from pathlib import Path
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SOURCES = {
    "Naturals.tla": "73f2a68412039aa86f37ad08f0d0fef50fa8327d0ad8806f515548c75e9d9d84",
    "Integers.tla": "071da69e5eea383d361ef308ba12ecc931bf968fcea98175c3bca419bbd8cbf2",
}


def main():
    lake = os.environ.get("LAKE", "lake")
    upstream = runpy.run_path(str(HERE.parent / "tla-parser" / "check.py"))
    subprocess.run(
        [lake, "build", "--wfail",
         "+Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs",
         "+Silmaril.Logic.Temporal.TLA.DataElab.IntegerSource.Defs",
         "+Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Thms"],
        cwd=ROOT,
        check=True,
    )
    with tempfile.TemporaryDirectory(prefix="silmaril-tla-integers-") as directory:
        for name, digest in SOURCES.items():
            url = f"{upstream['RAW']}/src/tla2sany/StandardModules/{name}"
            upstream["download"](url, Path(directory) / name, digest)
            print(f"{name} SHA-256 {digest}", flush=True)
        subprocess.run(
            [lake, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
             str(HERE / "IntegerArithmetic.lean")],
            cwd=ROOT,
            env={**os.environ, "SILMARIL_TLA_INTEGER_FIXTURES": directory,
                 "SILMARIL_TLA_INTEGER_REVISION": upstream["REVISION"]},
            check=True,
        )


if __name__ == "__main__":
    main()
