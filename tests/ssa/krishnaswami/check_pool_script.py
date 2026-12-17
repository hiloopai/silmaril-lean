"""Compare Neel Krishnaswami's SC scripts and both replay proofs with the public port."""

import csv
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

FIRST = "289d585a765bc1737371ed5ef57352dee26cf747"
SECOND = "e305ed935aa76ad0d3cbd30c7c9f76ce48d1cd1f"
TABLE = Path("docs/ssa/ssa-v2/delta-pool-script.tsv")
IMPORTS = {
    "PoolNamesMade": ["Runs.Thread.PoolInv", ".Par.Acts", "OpSpecs.Run.Support"],
    "PoolSidesOne": ["PoolSides.Thread.PoolSides", ".Thread.PoolFit"],
    "PoolUnifSwap": ["UnifRuns.Thread.PoolUnifRuns"],
    "PoolScript": [".Thread.PoolEnv", "DetRuns.Thread.EffRSmul"],
    "PoolUnifSecret": ["RefPoolScript", "RefPoolNamesMade", "RunSafety.Thread.PoolLeR"],
    "Replay289": ["RefPoolScript"],
}


def sources(root):
    """Read a checkout or copies stored under ROOT/REVISION/SOURCE_PATH."""
    src = {}
    with TABLE.open(encoding="utf-8") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            rev, path = row["revision"], row["source_path"]
            file = root / rev / path
            data = file.read_bytes() if file.is_file() else subprocess.check_output(
                ["git", "-C", root, "cat-file", "blob", f"{rev}:{path}"]
            )
            if hashlib.sha256(data).hexdigest() != row["sha256"]:
                raise ValueError(f"Source digest mismatch for {rev}:{path}")
            src[rev, Path(path).stem] = data.decode()
    for rev, count in [(FIRST, 4), (SECOND, 5)]:
        sc = src[rev, "SC"].splitlines()
        if sum("import SSA.SC.Thread." + n in sc for n in IMPORTS) != count:
            raise ValueError(f"Unexpected SC imports at {rev}")
    return src


def commands(source):
    # The pinned files have no nested comments. Retain the original proof text.
    source = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
    source = source.split("namespace SC.Pool\n", 1)[1].rsplit("end SC.Pool", 1)[0].strip()
    return [s.strip() for s in re.split(r"\n(?=[^\s|])", source)]


def reference(topic, src, checks):
    old = topic == "Replay289"
    stem = "PoolScript" if old else topic
    rev = SECOND if topic in ("PoolScript", "PoolUnifSecret") else FIRST
    scope = "SSA.V289d585a." if old else "SSA."
    root = scope + "SC.Pool"
    start = ["namespace " + root, "open _root_.SSA.Pool", "open Nom SepAlg",
             "open scoped Pointwise ProdAlg"]
    if old:
        start += ["open _root_.SSA.SC.Pool"]
    lines = ["module"]
    for name in IMPORTS[topic]:
        mod = name if name.startswith("Ref") else "Silmaril.SSA.Krishnaswami" + name + ".Thms"
        lines += ["public import " + mod]
    lines += ["@[expose] public section", "universe u"] + start
    cmds = commands(src[rev, stem])
    if old:
        newer = commands(src[SECOND, stem])
        if len(newer) != len(cmds) or any(
            a.split() != b.split() and not a.startswith("theorem Script.replay")
            for a, b in zip(cmds, newer)
        ):
            raise ValueError("An earlier declaration other than Script.replay changed")
        cmds = [cmds[0]] + cmds[cmds.index("section Replay"):]
    outer_vars, scopes = [], []
    for c in cmds:
        c = c.replace("Env 𝔸 W", "_root_.SSA.Pool.Env 𝔸 W")
        if c.startswith(("namespace ", "section ")):
            scopes.append(c.split()[1] if c.startswith("namespace ") else "")
        elif c.startswith("end "):
            scopes.pop()
        elif c.startswith("variable ") and not scopes:
            outer_vars.append(c)
        lines.append(c)
        decl = re.match(r"(?:theorem|def|instance|structure|inductive) (\S+)", c)
        if not decl:
            continue
        name = decl[1] if decl[1] != ":" else "inst" + c.split()[2] + "FinPerm"
        name = ".".join([s for s in scopes if s] + [name])
        checks.append(f"#check (rfl : @{root}.{name} = @{scope}Pool.{name})")
        # Enable the original field notation on types owned by SSA.Pool.
        ns, _, field = name.rpartition(".")
        if not scopes and ns in {"Step", "Known", "TAct", "EAct", "TokNamed", "FitsAt", "LeR", "MvLbl", "Env"}:
            lines.extend([f"end {root}", f"namespace SSA.Pool.{ns}",
                          f"export _root_.{root}.{ns} ({field})", f"end SSA.Pool.{ns}"])
            lines.extend(start + outer_vars)
    return lines + ["end " + root]


def main(root):
    src = sources(root)
    checks = []
    lean = ["lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ["LEAN_PATH"])
        modules = {"Ref" + k: reference(k, src, checks) for k in IMPORTS}
        modules["Pinned"] = ["module"] + ["public import " + k for k in modules]
        if len(checks) != 76:
            raise ValueError("Incomplete declaration list")
        modules["Aliases"] = ["module", "import Silmaril.SSA.KrishnaswamiPoolScript.Thms"] + checks
        for name, lines in modules.items():
            path = Path(tmp, name + ".lean")
            path.write_text("\n\n".join(lines) + "\n", encoding="utf-8")
            result = subprocess.run(lean + ["-R", tmp, "-o", path.with_suffix(".olean"), path],
                                    env=env, text=True, stdout=subprocess.PIPE)
            if result.returncode:
                sys.exit(result.stdout)
        audit = Path(__file__).with_name("PoolScriptAudit.lean")
        subprocess.run(lean + ["--run", audit], check=True, env=env)
        print(f"Checked both public spellings of {len(checks)} declarations.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Expected a local source checkout or directory of pinned revisions.")
    main(Path(sys.argv[1]))
