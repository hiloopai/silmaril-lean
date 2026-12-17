"""Compare the public D4 port with Neel Krishnaswami's pinned ssa-v2 sources.

Run under lake env, passing a local Git checkout containing both revisions.
Only temporary files are built. The source checkout is read-only.
"""

import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

BASE = "efc4d371f26243b144b542219110dfae3b6fc4c4"
PIN = "4a624ed5280b4ac5e75b33e45f8e074778a19d78"
ROOT = "Silmaril.SSA.KrishnaswamiRenameRun"
MANIFEST = Path("docs/ssa/ssa-v2/delta-rename-run.tsv")
SYS = "Generic/Machine/Run/SysRename"
POOL = "SC/Thread/PoolRenameRun"


def sources(repo):
    def git(*args):
        return subprocess.check_output(
            ["git", "--no-replace-objects", "-C", repo, *args],
            env=dict(os.environ, GIT_NO_LAZY_FETCH="1"),
        )

    def read(rev, path):
        return git("cat-file", "blob", f"{rev}:{path}")

    changes = git("diff", "--no-renames", "--name-status", BASE, PIN, "--", "lean/*.lean").decode()
    rows = ["source_path\tchange_since_efc4d371\tsha256_at_4a624ed5\tpublic_declarations_added\theader_for_delta"]
    delta = []
    result = {}
    for stem, count, header in [
        ("Generic", 0, "Thms"),
        (SYS, 15, "Run.SysRename.Thms"),
        ("SC", 0, "Thms"),
        (POOL, 4, "Thread.PoolRenameRun.Thms"),
    ]:
        path = f"lean/SSA/{stem}.lean"
        data = read(PIN, path)
        digest = hashlib.sha256(data).hexdigest()
        if count:
            change = "added"
            result[stem] = data.decode()
        else:
            change = "modified"
            module = (SYS if stem == "Generic" else POOL).replace("/", ".")
            added = f"import SSA.{module}\n".encode()
            if data.count(added) != 1 or data.replace(added, b"") != read(BASE, path):
                raise ValueError(f"Unexpected change to {path}")
        delta.append(f"{change[0].upper()}\t{path}")
        rows.append(f"{path}\t{change}\t{digest}\t{count}\t{ROOT}.{header}")
    if changes.splitlines() != delta or MANIFEST.read_text().splitlines() != rows:
        raise ValueError("The pinned Lean delta and published inventory differ")
    notes = read(PIN, "notes/concurrent/refinement.md")
    if hashlib.sha256(notes).hexdigest() != "31fe0dee7bc36b6f1d2b3d0a011b2524ab9a759c9d8b0d9fa5dbedaaca4d78c2":
        raise ValueError("Unexpected refinement.md at the source pin")
    return result


def reference(src):
    # Keep every declaration and proof at its source name. The old pool
    # types are in SSA.Pool here. No new port module enters the reference.
    headers = {
        "SSA.Generic.Machine.Run.Sys": "Silmaril.SSA.Krishnaswami.Run.Sys.Thms",
        "SSA.Generic.Nom.Restriction": "Silmaril.SSA.Krishnaswami.Nom.Restriction.Thms",
        "SSA.SC.Thread.PoolRename": "Silmaril.SSA.Krishnaswami.Thread.PoolRename.Thms",
        "SSA.Generic.Machine.Run.SysRename": "PinnedSysRename",
    }
    for name, stem in [("PinnedSysRename", SYS), ("PinnedPoolRenameRun", POOL)]:
        imports, body = src[stem].split("\n\n", 1)
        deps = ["public import " + headers[line.removeprefix("import ")] for line in imports.splitlines()]
        if stem == POOL:
            body = body.replace("\nopen SC\n", "\nopen _root_.SSA.Pool\n")
        yield name, "\n".join(["module", *deps, "@[expose] public section", body])


def main(repo):
    src = sources(repo)
    lean = ["lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ["LEAN_PATH"])
        for name, text in reference(src):
            f = Path(tmp, name + ".lean")
            f.write_text(text, encoding="utf-8")
            subprocess.run(lean + ["-R", tmp, "-o", f.with_suffix(".olean"), f], env=env, check=True)
        audit = Path(__file__).with_name("RenameRunAudit.lean")
        subprocess.run(lean + ["--run", audit, "--compare"], env=env, check=True)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Expected a local ssa-v2 Git checkout with the pinned revisions.")
    main(sys.argv[1])
