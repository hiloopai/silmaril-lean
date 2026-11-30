#!/usr/bin/env python3
"""Check the pinned Level 7 split guard, recipe, and definition bindings."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from level4_prefix import read_checked
from level7_prefix import FIDELITY, MANIFEST, REPAIRED, RUNTIME_PINS, stage_sixth_switch
from reconstruction import PROOF_PATH, manifest_table, stage_file

SOURCE_PINS = (
    ("ACL2/levels/level7.lisp", "540284f2856a602b5fc65c5e7bd9b8b23d4247eb5690f7cc10fb633c27d84068"),
    ("ACL2/clauses/split.lisp", "8627c36719bf2e5eb8b2b369d5740c0e89877b7ea1a502cdb283ffff322f1ff5"),
    ("ACL2/clauses/split-bldr.lisp", "59bf6af811f3c402248271dbd432005566248bc9ef5336996ea72d4c58c6ae8d"),
    ("ACL2/clauses/clean-clauses.lisp", "b271c85672bf76529316e07b457a62b26ddce99e054cd53d6cfae369d5c237b1"),
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("milawa", type=Path)
    parser.add_argument("audit7", type=Path)
    args = parser.parse_args()
    milawa = args.milawa.resolve()
    try:
        for name, digest in RUNTIME_PINS:
            read_checked(Path(name), digest)
        for name, digest in SOURCE_PINS:
            read_checked(milawa / name, digest)
        stream = read_checked(args.audit7 / "through-level7.events", REPAIRED)
        commands = stream.splitlines(keepends=True)
        records = [(command, None) for command in commands[:FIDELITY]]
        command, _ = records[-1]
        match = PROOF_PATH.search(command)
        if not match:
            raise ValueError("expected the pinned fidelity proof path")
        path = match[1].decode("ascii")
        records[-1] = command, path
        table = manifest_table(read_checked(args.audit7 / "level7-manifest.tsv", MANIFEST))
        repo = HERE.parents[1]
        with tempfile.TemporaryDirectory(prefix="milawa-level7-guards-") as temporary:
            work = Path(temporary)
            target = work / path
            target.parent.mkdir(parents=True)
            target.write_bytes(stage_file(milawa, table, path))
            stage_sixth_switch(args.audit7, work, records)
            fixtures = work / "fixtures"
            env = {**os.environ, "SILMARIL_LEVEL7_FIXTURES": str(fixtures),
                   "SBCL_USER_ARGS": "--dynamic-space-size 4096", "LC_ALL": "C"}
            acl2 = milawa / "ACL2"
            with (repo / "tests/milawa/level7-reference.lsp").open("rb") as source:
                result = subprocess.run([str(acl2 / "acl2-images/level7-symmetry")],
                                        cwd=acl2 / "bootstrap/level7", env=env, stdin=source,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                        timeout=45, check=False)
            if result.returncode != 44:
                sys.stderr.buffer.write(result.stdout)
                raise ValueError(f"expected the source fixture exit 44, got {result.returncode}")
            subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                            "--run", repo / "tests/milawa/SixthSwitch.lean", fixtures, work],
                           cwd=repo, check=True)
    except (KeyError, OSError, ValueError, subprocess.SubprocessError) as error:
        parser.exit(1, f"milawa Level 7 checks: {error}\n")


if __name__ == "__main__":
    main()
