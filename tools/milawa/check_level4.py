#!/usr/bin/env python3
"""Compare Level 4 native guards and graph witnesses with pinned Milawa source."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from generate_level3 import schema_fixtures
from generate_level4 import fixed_shapes, generate
from level4_prefix import load
from reconstruction import STAGES, manifest_table, stage_file
from replay import verified_bytes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("milawa", type=Path)
    parser.add_argument("audit", type=Path, help="external pinned #6137 audit directory")
    parser.add_argument("--manifest", type=Path)
    parser.add_argument("--level3-manifest", type=Path)
    args = parser.parse_args()
    pins = json.loads((HERE / "sources.json").read_text())
    repo = HERE.parents[1]
    try:
        table = manifest_table(verified_bytes(pins["firstSwitchManifest"], args.manifest)
                               + verified_bytes(pins["level3Manifest"], args.level3_manifest))
        _, _, level4_table = load(args.audit)
        table.update(level4_table)
        generated = repo / "opt-in/milawa/Silmaril/Logic/Milawa/Level4/Generated/Defs.lean"
        if generated.read_text() != generate(args.milawa):
            raise ValueError("checked-in Level 4 catalog differs from frozen generation")
        kernel = verified_bytes(pins["standaloneKernel"], args.milawa / "milawa.lsp")
        with tempfile.TemporaryDirectory(prefix="milawa-level4-guards-") as directory:
            work = Path(directory)
            source = work / "milawa.lsp"
            source.write_bytes(kernel)
            indexes = []
            for stage in (*STAGES, "level3", "level4"):
                name = f"{stage}.events"
                staged = work / name
                staged.write_bytes(stage_file(args.milawa.resolve(), table, f"Proofs/{name}"))
                indexes.append(staged)
            patterns = work / "patterns.txt"
            patterns.write_text(schema_fixtures(*fixed_shapes(args.milawa)), encoding="ascii")
            fixtures = work / "fixtures.txt"
            subprocess.run(["sbcl", "--script", repo / "tests/milawa/level3-reference.lisp",
                            source, *indexes, patterns, fixtures, "LEVEL4"], cwd=repo, check=True)
            subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                            "--run", repo / "tests/milawa/ThirdSwitch.lean", fixtures, indexes[-1]],
                           cwd=repo, check=True)
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"milawa level4: {error}\n")


if __name__ == "__main__":
    main()
