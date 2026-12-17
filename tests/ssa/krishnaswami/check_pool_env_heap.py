"""Re-elaborate Neel Krishnaswami's six SC pool environment-heap theorems.

Run under lake env. With an optional local Git store, also verify the full
pinned delta and its SSA import closure. No network or checkout is used.
"""

import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

BASE = "65c6efbd780080efc293bff9c46334581a70db0b"
PIN = "773b180849813a2c6b48645439f8c85c8ed5727a"
TOK = "cd7d3314710bc0bb2a140bbb4a6c12b79718d731"
CORE = "5e403d3619d918e91a5f4ec15d271ac86549aa03bbbf0d57dd7154821f221bf0"
CLOSURE = "92add8cdbbb3d556bf78942bbb3fc66c439aa4a6619f0467d0057202cb8277e2"
MANIFEST = Path("docs/ssa/ssa-v2/delta-pool-env-heap.tsv")
MODULE = "lean/SSA/SC/Thread/PoolEnvHeap.lean"
TOPIC = "SSA/KrishnaswamiPoolEnvHeap/Thread/PoolEnvHeap"
HEADER = Path("Silmaril", TOPIC, "Thms.lean")
PROOF = Path("Silmaril/Proofs", TOPIC + ".lean")
DEPS = {
    "SSA.SC.Thread.PoolSide": "Silmaril.SSA.Krishnaswami.Thread.PoolSide.Thms",
    "SSA.SC.Thread.PoolTokNamed": "Silmaril.SSA.KrishnaswamiTokNamed.Thread.PoolTokNamed.Thms",
    "SSA.Generic.Machine.Par.Acts": "Silmaril.SSA.Krishnaswami.Par.Acts.Thms",
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_predicates(blob):
    # These seven source declarations have indented continuations. Compare
    # the declaration text (including Step constructors) without docstrings.
    def declaration(text, start):
        text = re.sub(r"/-.*?-/", "", text, flags=re.S)
        lines = [line for line in text.splitlines() if line.strip()]
        i, = [i for i, line in enumerate(lines) if line.startswith(start + " ")]
        j = i + 1
        while j < len(lines) and lines[j].startswith(" "):
            j += 1
        return lines[i:j]

    for source, header, starts in [
        ("SC/Thread/PoolParts", "Krishnaswami/Thread/PoolParts",
         ["structure FitsAt", "def Fits", "inductive Step"]),
        ("SC/Thread/PoolTokNamed", "KrishnaswamiTokNamed/Thread/PoolTokNamed", ["def ValSwap"]),
        ("Generic/Machine/Par/Acts", "Krishnaswami/Par/Acts", ["structure LocalAct"]),
        ("Generic/Machine/Run/Defs", "Krishnaswami/Run/Defs", ["def NomSepAlg.W1"]),
        ("Generic/Thread/BigJoin", "Krishnaswami/Thread/BigJoin", ["inductive BigJoin"]),
    ]:
        src = blob(PIN, f"lean/SSA/{source}.lean").decode()
        dst = Path("Silmaril/SSA", header, "Defs.lean").read_text(encoding="utf-8")
        for start in starts:
            if declaration(src, start) != declaration(dst, start):
                raise ValueError(f"Changed predicate {start}")


def pinned(repo):
    def git(*args):
        return subprocess.check_output(
            ["git", "--no-replace-objects", "-C", repo, *args],
            env=dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL=""),
        )

    def blob(rev, path):
        return git("cat-file", "blob", f"{rev}:{path}")

    # Use the commit object even in a shallow store.
    meta = git("cat-file", "commit", PIN).split(b"\n\n", 1)[0]
    if re.findall(rb"^parent (.+)$", meta, re.M) != [BASE.encode()]:
        raise ValueError("Wrong direct parent")
    paths = ["lean/LAYOUT.md", "lean/SSA/SC.lean", MODULE, "notes/concurrent/README.md",
             "notes/concurrent/lean.md", "notes/concurrent/refinement.md"]
    changes = git("diff", "--no-renames", "--name-status", BASE, PIN).decode().splitlines()
    if changes != [("A" if p == MODULE else "M") + "\t" + p for p in paths]:
        raise ValueError("Unexpected source delta")
    rows = ["source_path\tsha256_at_65c6efbd\tsha256_at_773b1808"]
    for path in paths:
        prev = "-" if path == MODULE else digest(blob(BASE, path))
        rows.append(f"{path}\t{prev}\t{digest(blob(PIN, path))}")
    if MANIFEST.read_text().splitlines() != rows:
        raise ValueError("Source hashes differ from published manifest")
    all_sc = blob(PIN, "lean/SSA/SC.lean")
    added = b"import SSA.SC.Thread.PoolEnvHeap\n"
    if all_sc.count(added) != 1 or all_sc.replace(added, b"") != blob(BASE, "lean/SSA/SC.lean"):
        raise ValueError("Unexpected change to SC umbrella")

    # Traverse only this module's SSA imports. Compare Git blob IDs at all
    # three revisions and hash the sorted path/blob inventory.
    todo = [MODULE]
    seen = {}
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        data = blob(PIN, path)
        oid = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
        seen[path] = oid
        if path != MODULE:
            ids = git("rev-parse", *(f"{rev}:{path}" for rev in (PIN, BASE, TOK)))
            if ids.decode().splitlines() != [oid] * 3:
                raise ValueError(f"Changed dependency {path}")
        for dep in re.findall(r"^import (SSA\.\S+)", data.decode(), re.M):
            todo.append("lean/" + dep.replace(".", "/") + ".lean")
    del seen[MODULE]
    inventory = "".join(f"{p}\t{seen[p]}\n" for p in sorted(seen))
    if len(seen) != 89 or digest(inventory.encode()) != CLOSURE:
        raise ValueError("Unexpected source import closure")
    src = blob(PIN, MODULE).decode()
    if re.findall(r"^import (\S+)", src, re.M) != list(DEPS):
        raise ValueError("Unexpected direct imports")
    check_predicates(blob)
    print("Verified six changed files, 89 unchanged SSA dependencies and seven predicate texts.", flush=True)
    return src[src.index("universe u\n"):]


def once(s, old, new):
    if s.count(old) != 1:
        raise ValueError(f"Expected exactly one occurrence of {old!r}")
    return s.replace(old, new)


# Keep the section instance in both step signatures without an unused
# section-variable warning. The public header retains the original section.
BINDERS = "[Nominal 𝔸 X] {M : Machine 𝔸 S W}"
RET = "[∀ k, Nominal 𝔸 (S.Ret k)]"
ADJUST = [
    ("open SC\n", "open _root_.SSA.Pool\n"),
    (RET + " " + BINDERS + "\n", RET + "\n"),
    *[(f"theorem Step.{n} ", f"theorem Step.{n} {BINDERS}\n    ") for n in ("env_heap", "valSwap")],
]
SPLIT = [
    ("namespace SC.Pool\n", "namespace SC.Pool.Proofs\n"),
    ("end SC.Pool\n", "end SC.Pool.Proofs\n"),
    ("h.env_heap rfl", "FitsAt.env_heap h rfl"),
    ("hz.valSwap hW hV", "FitsAt.valSwap hW hV hz"),
    ("hF.valSwap hW hV", "FitsAt.valSwap hW hV hF"),
    ("h.env_heap hW hL", "Step.env_heap hW hL h"),
]


def reference(repo):
    header = HEADER.read_text(encoding="utf-8")
    proof = PROOF.read_text(encoding="utf-8")
    imports = ["public import " + h for h in DEPS.values()]
    for text, extra in [(proof, []), (header, ["import " + ".".join(PROOF.with_suffix("").parts)])]:
        if re.findall(r"^(?:public )?import .+$", text, re.M) != imports + extra:
            raise ValueError("Wrong public or implementation imports")
    core = proof[proof.index("universe u\n"):]
    for old, new in reversed(ADJUST + SPLIT):
        core = once(core, new, old)
    if digest(core.encode()) != CORE:
        raise ValueError("Proof text does not reconstruct the pinned declarations")
    src = core if repo is None else pinned(repo)
    if re.sub(r"/--.*?-/\n", "", src, flags=re.S) != core:
        raise ValueError("Declarations differ from pinned source")
    # Compare the literal section binders and six theorem statements before
    # elaboration. The expression-level check also covers inferred parameters.
    for pattern, count in [(r"^variable .*?(?=\n\n)", 2), (r"^theorem .*?(?= :=(?: by)?\n)", 6)]:
        sigs = re.findall(pattern, src, re.M | re.S)
        if len(sigs) != count or sigs != re.findall(pattern, header, re.M | re.S):
            raise ValueError("Header changed a source signature")
    # Elaborate as one module, with the original proof scripts and field calls.
    for old, new in ADJUST:
        src = once(src, old, new)
    src = once(once(src, "namespace SC.Pool\n", "namespace Pool\n"), "end SC.Pool\n", "end Pool\n")
    return "\n".join(["module", *imports, "public section", src])


def main(repo):
    text = reference(repo)
    lean = ["lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ["LEAN_PATH"])
        f = Path(tmp, "PinnedPoolEnvHeap.lean")
        f.write_text(text, encoding="utf-8")
        subprocess.run(lean + ["-R", tmp, "-o", f.with_suffix(".olean"), f], env=env, check=True)
        audit = Path(__file__).with_name("PoolEnvHeapAudit.lean")
        subprocess.run(lean + ["--run", audit, "--compare"], env=env, check=True)


if __name__ == "__main__":
    if len(sys.argv) > 2:
        sys.exit("Expected at most one local Git store.")
    main(sys.argv[1] if len(sys.argv) == 2 else None)
