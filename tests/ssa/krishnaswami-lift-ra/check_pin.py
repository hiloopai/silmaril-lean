"""Check the ten RA modules of Neel Krishnaswami's ssa-v2 in a local Git store."""

import csv
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

BASE = "ff77e9047eafd3ef8dc127ac841d28152639861d"
PIN = "2cf150eaba886f3be0bd3ebb420418dd3dac3aef"
HERE = Path(__file__).parent
ROOT = Path("Silmaril/SSA/KrishnaswamiLift/RA")
STAGE = Path("Silmaril/Proofs/SSA/KrishnaswamiLift/RA/Atomic/StageExample.lean")


def git(repo, *args):
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", repo, *args],
        env=dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL=""),
    )


def declarations(text):
    # Enumerate only the named theorems in these ten files.
    scope = []
    for line in text.splitlines():
        if line.startswith("namespace "):
            scope.append(line.split()[1])
        elif scope and line == "end " + scope[-1]:
            scope.pop()
        elif line.startswith("theorem "):
            name = line.split()[1]
            yield name[7:] if name.startswith("_root_.") else ".".join([*scope, name])


def check_stage(src):
    # Only this proof needs to replay the typing constructors themselves.
    def proof(text, name):
        body = text.split("theorem " + name + " (μ : Mode)", 1)[1].split(" := by\n", 1)[1]
        return body.split("\n\n", 1)[0]

    body = proof(src, "casOnce_der")
    changes = {"SEOp": "SEOpD16", "Ref.obsA": "Designated.Ref.obsA",
               **{n: "Counting." + n for n in ("iapp", "iapp_smul", "IFam", "iapp_zero", "iapp_other")}}
    for old, new in changes.items():
        body = re.sub(r"\b" + re.escape(old) + r"\b", new, body)
    if proof(STAGE.read_text(encoding="utf-8"), "Proofs.casOnce_der") != body:
        raise ValueError("The stage derivation differs from the lowered proof script")


def check(repo):
    with (HERE / "source.tsv").open(encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    with (HERE / "names.tsv").open(encoding="utf-8") as f:
        pairs = list(csv.reader(f, delimiter="\t"))
    names = dict(pairs)
    if len(rows) != 10 or len(names) != 44 or len(pairs) != 44:
        raise ValueError("Expected 10 modules and 44 name pairs")
    seen = set()
    for row in rows:
        module = row["module"]
        if not re.fullmatch(r"SSA\.RA\.(Atomic\.)?[A-Za-z]+", module):
            raise ValueError("Unexpected source module")
        path = "lean/" + module.replace(".", "/") + ".lean"
        data = git(repo, "cat-file", "blob", PIN + ":" + path)
        if hashlib.sha256(data).hexdigest() != row["sha256_at_2cf150ea"]:
            raise ValueError(f"Unexpected digest of {path}")
        if data != git(repo, "cat-file", "blob", BASE + ":" + path):
            raise ValueError(f"Changed module {path}")
        src = data.decode()
        included = set(declarations(src)) & names.keys()
        header = ROOT / module.removeprefix("SSA.RA.").replace(".", "/") / "Thms.lean"
        port = list(declarations(header.read_text(encoding="utf-8")))
        if seen & included or len(included) != int(row["lifted"]):
            raise ValueError(f"Unexpected declarations in {module}")
        if sorted(port) != sorted(names[n] for n in included):
            raise ValueError(f"Wrong name or module in {header}")
        if module == "SSA.RA.Atomic.StageExample":
            check_stage(src)
        seen.update(included)
    if seen != names.keys():
        raise ValueError("Incomplete source coverage")
    print("Verified ten identical pinned modules, 44 declaration locations and the stage derivation.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Expected a local Git store with both pinned revisions.")
    check(sys.argv[1])
