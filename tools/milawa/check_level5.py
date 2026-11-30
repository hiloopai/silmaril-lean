#!/usr/bin/env python3
"""Compare Level 5 recipes, wrapper gates and pins against the standalone export."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from generate_level3 import schema_fixtures
from generate_level5 import MANUAL, UNSUPPORTED, generate, source
from level4_prefix import load, read_checked
from level5_prefix import MANIFEST
from reconstruction import STAGES, manifest_table, stage_file
from replay import verified_bytes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("milawa", type=Path)
    parser.add_argument("audit4", type=Path)
    parser.add_argument("audit5", type=Path)
    parser.add_argument("--manifest", type=Path)
    parser.add_argument("--level3-manifest", type=Path)
    args = parser.parse_args()
    pins = json.loads((HERE / "sources.json").read_text())
    repo = HERE.parents[1]
    try:
        table = manifest_table(verified_bytes(pins["firstSwitchManifest"], args.manifest)
                               + verified_bytes(pins["level3Manifest"], args.level3_manifest))
        _, _, level4_table = load(args.audit4)
        table.update(level4_table)
        table.update(manifest_table(read_checked(args.audit5 / "level5-manifest.tsv", MANIFEST)))
        definitions, dispatcher = source(args.milawa)
        fixed = [name for name, _ in dispatcher if name not in (MANUAL | UNSUPPORTED)]
        generated = repo / "opt-in/milawa/Silmaril/Logic/Milawa/Level5/Generated/Defs.lean"
        if generated.read_text() != generate(args.milawa, definitions, dispatcher, fixed):
            raise ValueError("checked-in Level 5 catalog differs from frozen generation")
        kernel = verified_bytes(pins["standaloneKernel"], args.milawa / "milawa.lsp")
        with tempfile.TemporaryDirectory(prefix="milawa-level5-guards-") as directory:
            work = Path(directory)
            source_path = work / "milawa.lsp"
            source_path.write_bytes(kernel)
            indexes = []
            for stage in (*STAGES, "level3", "level4", "level5"):
                name = f"{stage}.events"
                staged = work / name
                staged.write_bytes(stage_file(args.milawa.resolve(), table, f"Proofs/{name}"))
                indexes.append(staged)
            patterns = work / "patterns.txt"
            patterns.write_text(schema_fixtures(definitions, fixed), encoding="ascii")
            fixtures = work / "fixtures.txt"
            subprocess.run(["sbcl", "--script", repo / "tests/milawa/level3-reference.lisp",
                            source_path, *indexes, patterns, fixtures, "LEVEL5"], cwd=repo, check=True)
            subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                            "--run", repo / "tests/milawa/FourthSwitch.lean", fixtures, indexes[-1]],
                           cwd=repo, check=True)
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"milawa level5: {error}\n")


if __name__ == "__main__":
    main()
