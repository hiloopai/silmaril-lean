#!/usr/bin/env python3
"""Compare the restricted Level 6 successor with the pinned standalone definitions."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from level4_prefix import read_checked
from level6_prefix import REPAIRED, definition_pins
from reconstruction import STAGES, manifest_table, stage_file
from replay import verified_bytes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("milawa", type=Path)
    parser.add_argument("audit6", type=Path)
    args = parser.parse_args()
    pins = json.loads((HERE / "sources.json").read_text())
    repo = HERE.parents[1]
    try:
        table = manifest_table(read_checked(args.audit6 / "manifest.tsv",
                               "8df3337cb2109b1b879896f4a2c0c1731258ee057db2b8fc13eafebf692c0135"))
        commands = read_checked(args.audit6 / "through-level6.events", REPAIRED).splitlines(keepends=True)
        kernel = verified_bytes(pins["standaloneKernel"], args.milawa / "milawa.lsp")
        with tempfile.TemporaryDirectory(prefix="milawa-level6-guards-") as directory:
            work = Path(directory)
            source_path = work / "milawa.lsp"
            source_path.write_bytes(kernel)
            indexes = []
            for stage in (*STAGES, "level3", "level4", "level5", "level6"):
                name = f"{stage}.events"
                staged = work / name
                staged.write_bytes(stage_file(args.milawa.resolve(), table, f"Proofs/{name}"))
                indexes.append(staged)
            definitions = work / "pins.events"
            definitions.write_bytes(definition_pins(commands))
            patterns = work / "patterns.txt"
            patterns.write_text("")
            fixtures = work / "fixtures.txt"
            subprocess.run(["sbcl", "--script", repo / "tests/milawa/level3-reference.lisp",
                            source_path, *indexes, patterns, fixtures, "LEVEL6"], cwd=repo, check=True)
            subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                            "--run", repo / "tests/milawa/FifthSwitch.lean", fixtures, definitions],
                           cwd=repo, check=True)
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"milawa level6: {error}\n")


if __name__ == "__main__":
    main()
