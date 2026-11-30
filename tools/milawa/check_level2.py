#!/usr/bin/env python3
"""Compare Lean's direct and witness paths with hash-verified Level 2 source."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
from pathlib import Path
import subprocess
import tempfile
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[2]
TESTS = ROOT / "tests/milawa"
ACL2_COMMIT = "bc6f4f49e81a0711214a8d91f0d06e0e084d2204"
SOURCE = f"https://raw.githubusercontent.com/acl2/acl2/{ACL2_COMMIT}/books/projects/milawa"
# Argument order expected by level2-reference.lisp.
SOURCES = {
    "milawa.lsp": "7d02cc564b294aa6239567f2f368e52ce54fbbce2e81f4458c56a86da1b7c2ce",
    "ACL2/defderiv/context.lisp": "c9550591ba1997b2d026c1f64b37363faf78860cd56bfa16a93154231722c919",
    "ACL2/defderiv/defderiv.lisp": "90029284e66fdd3bcb8844e4d046fe584b83a4e5010f6b13a27fdc8f0794442c",
    "ACL2/levels/level2.lisp": "2a27ac4f4f8bb1c206bc2098197308ca264b4a0af95a8a0ba123d45f5a75357b",
    "ACL2/build/prop.lisp": "5a703171d86298ca3d30129d4c9c13fcfcb1b30e4818738d3b7b6e147513cbd4",
    "ACL2/rewrite/prop.lisp": "59b2b213ac8b25461e111ad853786e0c9c8b6fde79779d782c3c30b9ef6db0f0",
    "ACL2/clauses/prop.lisp": "4ca7e5decd893965ce5861be95770c5e20fef37505439ba76ecc9cb617751d37",
}


def stage_source(work, local, path):
    if local is None:
        with urlopen(f"{SOURCE}/{path}", timeout=30) as stream:
            data = stream.read()
    else:
        data = (local / path).read_bytes()
    if hashlib.sha256(data).hexdigest() != SOURCES[path]:
        raise ValueError(f"SHA-256 mismatch for {path}")
    staged = work / path
    staged.parent.mkdir(parents=True, exist_ok=True)
    staged.write_bytes(data)
    return staged


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--milawa-dir", type=Path,
                        help="use the pinned books/projects/milawa tree from a local checkout")
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory(prefix="milawa-level2-") as directory:
            work = Path(directory)
            with ThreadPoolExecutor() as workers:
                sources = list(workers.map(
                    lambda path: stage_source(work, args.milawa_dir, path), SOURCES))
            fixtures = work / "fixtures.sexp"
            subprocess.run(["sbcl", "--script", TESTS / "level2-reference.lisp",
                            *sources, fixtures], cwd=ROOT, check=True)
            subprocess.run(["lake", "env", "lean", "-DautoImplicit=false",
                            "-DwarningAsError=true", "--run", TESTS / "Level2.lean", fixtures],
                           cwd=ROOT, check=True)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"milawa level2: {error}\n")


if __name__ == "__main__":
    main()
