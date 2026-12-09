#!/usr/bin/env python3
"""Check pinned sequence denotations, BoundedQueue safety and its proof tree, SelectSeq and CASE."""

import os
from pathlib import Path
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PARSER = HERE.parent / "tla-parser"
NAMED_FUNCTIONS = HERE.parent / "tla-named-functions"
QUEUE_SHA256 = "a92c8cfcb94e6a88b96d2d260def76c66bdffb45472c5df1a50c6223640ecccf"


def main():
    lake = os.environ.get("LAKE", "lake")
    staging = runpy.run_path(str(PARSER / "check.py"))
    memory = runpy.run_path(str(NAMED_FUNCTIONS / "check.py"))
    if memory["REVISION"] != staging["REVISION"]:
        raise RuntimeError("review the pinned CASE source revisions")
    queue = PARSER / "BoundedQueue.tla"
    staging["verify"](queue, QUEUE_SHA256)
    subprocess.run(
        [lake, "build", "--wfail",
         "+Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs",
         "+Silmaril.Logic.Temporal.TLA.DataElab.Case.Thms",
         "+Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Thms",
         "+Silmaril.Logic.Temporal.TLA.DataElab.Sequences.SelectSeq.Thms",
         "+Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Thms",
         "+Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Thms",
         "+Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Thms"],
        cwd=ROOT,
        check=True,
    )
    with tempfile.TemporaryDirectory(prefix="silmaril-tla-sequences-") as directory:
        memory["stage_write_through_cache_sources"](staging, Path(directory))
        for fixture in ("BoundedQueue.lean", "SelectSeq.lean", "Case.lean"):
            subprocess.run(
                [lake, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                 str(HERE / fixture)],
                cwd=ROOT,
                env={**os.environ, "SILMARIL_TLA_SEQUENCE_FIXTURES": directory,
                     "SILMARIL_TLA_SEQUENCE_REVISION": staging["REVISION"],
                     "SILMARIL_TLA_QUEUE_FIXTURE": str(queue)},
                check=True,
            )


if __name__ == "__main__":
    main()
