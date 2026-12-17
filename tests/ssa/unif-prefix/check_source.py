"""Compare Krishnaswami's four pinned modules in an isolated Lean environment.

Run under lake env, passing a local Git checkout of ssa-v2. No network is used.
"""

import csv
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

BASE = "8f0221eb387cd6d8c28889dfcb8d7a257952d98c"
NOTE = "a0df8a55949fdcec3d9197f550707a72d924173a"
PIN = "dc3d317947fdbd82d63c40be66322a379f4c297c"
PORT = "Silmaril.SSA.Krishnaswami"
SOURCES = {
    "SSA.Generic.Machine.Run.SysSeqReach": "RefSeq",
    "SSA.SC.Thread.PoolLate": "RefLate",
    "SSA.SC.Thread.PoolLazy": "RefLazy",
    "SSA.SC.Thread.PoolUnifPrefix": "RefPrefix",
}
IMPORTS = {
    "SSA.Generic.Machine.Run.SysSeq": PORT + "SysSeq.Run.SysSeq.Thms",
    "SSA.SC.Thread.PoolNomBeside": PORT + ".Thread.PoolNomBeside.Thms",
    "SSA.SC.Thread.PoolNamesMade": PORT + "PoolScript.Thread.PoolNamesMade.Thms",
    "SSA.SC.Thread.PoolLiberal": PORT + "PoolLiberal.Thread.PoolLiberal.Thms",
    "SSA.SC.Thread.PoolResume": PORT + "Runs.Thread.PoolResume.Thms",
    "SSA.SC.Thread.PoolUnifSecret": PORT + "PoolScript.Thread.PoolUnifSecret.Thms",
    "Mathlib.Algebra.Group.Action.Sum": "Mathlib.Algebra.Group.Action.Sum",
    **SOURCES,
}


def pinned(root):
    def git(*args):
        return subprocess.check_output(
            ["git", "-C", root, *args], env=dict(os.environ, GIT_NO_LAZY_FETCH="1")
        )

    changes = {}
    for base, revision in [(BASE, NOTE), (NOTE, PIN)]:
        for line in git("diff", "--name-status", base, revision).decode().splitlines():
            status, path = line.split("\t")
            changes[revision, path] = {"M": "modified", "A": "added"}[status]

    sources = {}
    with open("docs/ssa/ssa-v2/delta-unif-prefix.tsv", encoding="utf-8") as file:
        for row in csv.DictReader(file, delimiter="\t"):
            rev, path = row["revision"], row["source_path"]
            if changes.pop((rev, path)) != row["status"]:
                raise ValueError(f"Unexpected change at {rev}:{path}")
            data = git("cat-file", "blob", f"{rev}:{path}")
            if hashlib.sha256(data).hexdigest() != row["sha256"]:
                raise ValueError(f"Digest mismatch at {rev}:{path}")
            header = "-"
            if path.endswith(".lean"):
                header = PORT + "UnifPrefix"
                if row["status"] == "added":
                    mod = path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")
                    header += "." + ".".join(mod.split(".")[-2:])
                    sources[mod] = data.decode()
                header += ".Thms"
            if row["header"] != header:
                raise ValueError(f"Header mismatch for {path}")
    if changes or sources.keys() != SOURCES.keys():
        raise ValueError("Incomplete manifest")
    return sources


def inventory(sources):
    # Command inventory for these four files, whose top-level commands are
    # unindented. Audit.lean checks the resulting owners and kernel constants.
    with open("docs/ssa/ssa-v2/unif-prefix-names.tsv", encoding="utf-8") as file:
        expected = [(r["module"], r["kind"], r["source"])
                    for r in csv.DictReader(file, delimiter="\t")]
    actual = []
    for mod, text in sources.items():
        scopes = []
        text = re.sub(r"/-.*?-/", "", text, flags=re.S)
        for line in text.splitlines():
            if line.startswith(("namespace ", "section ")):
                scopes.append(line.split()[1] if line.startswith("namespace ") else "")
            elif line.startswith("end "):
                scopes.pop()
            elif m := re.match(r"^(def|structure|inductive|instance|private theorem|theorem) (\S+)", line):
                kind, name = m.groups()
                if kind == "instance" and name.startswith("["):
                    name = "instSMulFinPermOfMulActionOfArgOfRetOfNominal"
                actual.append((mod, kind.split()[0], ".".join(filter(None, [*scopes, name]))))
        if scopes:
            raise ValueError(f"Unclosed namespace in {mod}")
    if sorted(actual) != sorted(expected):
        raise ValueError("Source declarations differ from the name table")


def reference(s):
    # Keep the proof scripts unsplit. The existing pool types live in SSA.Pool.
    s = re.sub(r"^import (\S+)$", lambda m: "public import " + IMPORTS[m[1]], s, flags=re.M)
    s = s.replace("open SC\n", "open _root_.SSA.Pool\n")
    s = s.replace("Env 𝔸 W", "SSA.Pool.Env 𝔸 W")
    # Register the original method names on the imported types. Closing and
    # reopening the namespace restores the file's variables at each export.
    exported = {"Env.late", "Env.Conf", "Env.rest", "Env.lazy", "MvOk.supp_part",
                "MvOk.supports", "LeR.given_named"}
    variables = []
    result = []
    depth = 0
    for block in re.split(r"\n(?=^\S)", s, flags=re.M):
        result.append(block)
        if block.startswith(("namespace ", "section ")):
            depth += 1
        if block.startswith("end "):
            depth -= 1
        if block.startswith("variable ") and depth == 2:
            variables.append(block)
        m = re.match(r"(?:theorem|def|structure) (\S+)", block)
        if m and m[1] in exported:
            ns, name = m[1].split(".")
            result.extend(["end SC.Pool", f"namespace Pool.{ns}",
                           f"export _root_.SSA.SC.Pool.{ns} ({name})",
                           f"end Pool.{ns}", "namespace SC.Pool", *variables])
    s = "\n".join(result)
    i = s.index("namespace SSA")
    return "module\n\n" + s[:i] + "@[expose] public section\n\n" + s[i:]


def main(root):
    sources = pinned(root)
    inventory(sources)
    lean = ["lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ["LEAN_PATH"])
        for mod, name in SOURCES.items():
            file = Path(tmp) / (name + ".lean")
            file.write_text(reference(sources[mod]), encoding="utf-8")
            subprocess.run(lean + ["-R", tmp, "-o", file.with_suffix(".olean"), file],
                           env=env, check=True)
        audit = Path(__file__).with_name("Audit.lean")
        subprocess.run(lean + ["--run", audit, "--compare"], env=env, check=True)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Expected a local Git checkout containing the three source revisions.")
    main(Path(sys.argv[1]))
