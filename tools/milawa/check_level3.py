#!/usr/bin/env python3
"""Compare the restricted Lean Level 3 checker with pinned native guards and wrapper."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

# Permit local imports under Python isolated mode.
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from reconstruction import STAGES, manifest_table, stage_file
from replay import verified_bytes
from generate_level3 import emit, fixture_patterns


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("milawa", type=Path, help="generated ACL2 books/projects/milawa")
    parser.add_argument("--manifest", type=Path, help="local copy of the first-switch manifest")
    parser.add_argument("--level3-manifest", type=Path, help="local copy of the Level 3 manifest")
    args = parser.parse_args()
    pins = json.loads((HERE / "sources.json").read_text())
    root = HERE.parents[1]
    try:
        table = manifest_table(verified_bytes(pins["firstSwitchManifest"], args.manifest)
                               + verified_bytes(pins["level3Manifest"], args.level3_manifest))
        generated = root / "opt-in/milawa/Silmaril/Logic/Milawa/Level3/Generated/Defs.lean"
        if generated.read_text() != emit(args.milawa):
            raise ValueError("checked-in recipes differ from pinned defderiv generation")
        kernel = verified_bytes(pins["standaloneKernel"], args.milawa / "milawa.lsp")
        with tempfile.TemporaryDirectory(prefix="milawa-level3-guards-") as directory:
            work = Path(directory)
            source = work / "milawa.lsp"
            source.write_bytes(kernel)
            indexes = []
            for stage in (*STAGES, "level3"):
                name = f"{stage}.events"
                staged = work / name
                staged.write_bytes(stage_file(args.milawa.resolve(), table, f"Proofs/{name}"))
                indexes.append(staged)
            fixtures = work / "fixtures.txt"
            patterns = work / "patterns.txt"
            patterns.write_text(fixture_patterns(args.milawa), encoding="ascii")
            subprocess.run(["sbcl", "--script", root / "tests/milawa/level3-reference.lisp",
                            source, *indexes, patterns, fixtures], cwd=root, check=True)
            subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                            "--run", root / "tests/milawa/SecondSwitch.lean", fixtures, indexes[-1]],
                           cwd=root, check=True)
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"milawa level3: {error}\n")


if __name__ == "__main__":
    main()
