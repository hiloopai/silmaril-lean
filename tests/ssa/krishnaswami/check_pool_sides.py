"""Re-elaborate Neel Krishnaswami's SC additions for PoolSidesAudit.lean.

Run from the Silmaril root with lake env python3 and the path to a local
ssa-v2 Git checkout. No network or changes to that checkout are needed.
"""

import csv
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

PIN = "efc4d371f26243b144b542219110dfae3b6fc4c4"
MANIFEST = Path("docs/ssa/ssa-v2/delta-pool-sides.tsv")


def sources(repo):
    result = {}
    with MANIFEST.open(encoding="utf-8") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            path = row["source_path"]
            data = subprocess.check_output(["git", "-C", repo, "cat-file", "blob", f"{PIN}:{path}"])
            if hashlib.sha256(data).hexdigest() != row["sha256_at_efc4d371"]:
                raise ValueError(f"Source digest mismatch for {path}")
            result[path] = data.decode().splitlines()
    return result


def reference(src):
    # Pool types in the earlier public port live in SSA.Pool. Install only
    # the field notation needed to elaborate the source bodies unchanged.
    pool = src["lean/SSA/SC/Thread/PoolSides.lean"]
    exports = {
        144: ("Tbl", "Has Keeps"),
        357: ("TAct", "sides"),
        383: ("EAct", "sides"),
        446: ("Known", "tk_thr tk_out tk_keeps tk_env"),
    }
    lines = [
        "module",
        "public import Silmaril.SSA.KrishnaswamiTokNamed.Thread.PoolTokNamed.Thms",
        "public import Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Thms",
        "@[expose] public section",
    ]
    for i, line in enumerate(pool[2:], 3):
        lines.append("open _root_.SSA.Pool" if line == "open SC" else line)
        if i in exports:
            name, members = exports[i]
            lines += [
                "end SC.Pool",
                f"namespace Pool.{name}",
                f"export _root_.SSA.SC.Pool.{name} ({members})",
                f"end Pool.{name}",
                "namespace SC.Pool",
            ]
            # Reinstate the source variables at this line.
            lines += pool[69:71]
            if i >= 223:
                lines += pool[222:223]
            if i >= 424:
                lines += pool[386:387] + pool[423:425]
    yield "PinnedPool", lines

    # The earlier token header already supplies the first three theorems.
    std = src["lean/SSA/SC/Std/TokNamed.lean"]
    yield "Pinned", [
        "module",
        "public import PinnedPool",
        "public import Silmaril.SSA.KrishnaswamiTokNamed.Std.TokNamed.Thms",
        "@[expose] public section",
        "namespace SSA.SC.Std",
        "open _root_.SSA.Std hiding thr",
        "open _root_.SSA.Designated.SC.Std (thr)",
        "open Nom SepAlg",
        "open scoped Pointwise ProdAlg",
        "variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]",
        *std[94:119],
        "end SSA.SC.Std",
    ]


def main(repo):
    src = sources(repo)
    lean = ["lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ["LEAN_PATH"])
        for name, lines in reference(src):
            file = Path(tmp, name + ".lean")
            file.write_text("\n".join(lines) + "\n", encoding="utf-8")
            subprocess.run(lean + ["-R", tmp, "-o", file.with_suffix(".olean"), file],
                           env=env, check=True)
        audit = Path(__file__).with_name("PoolSidesAudit.lean")
        subprocess.run(lean + ["--run", audit], env=env, check=True)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Expected the path to a local ssa-v2 Git checkout.")
    main(sys.argv[1])
