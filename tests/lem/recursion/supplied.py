"""Replay the supplied mutual-clause fixtures with pinned Lem and check printed signatures and row order."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check import HERE, REV, URL, fetch, run


def printed(text, hol, source):
    if hol:
        block = text.split("Defn.Hol_multi_defns", 1)[1].split("`")[1]
        rows, signatures = [], []
        for clause in block.split("/\\"):
            match = re.fullmatch(r"\(\((\w+):([^)]+)\) (.*)\)", clause.strip())
            if not match:
                raise ValueError(f"unexpected HOL4 clause {clause}")
            name, typ, body = match.groups()
            signatures.append((name, typ))
            rows.append(f"{name} {body}".replace("clauses$f", "Clauses.f"))
    else:
        header, block = text.split("function (sequential,domintros)", 1)[1].split(" where ", 1)
        signatures = re.findall(r"(\w+)\s*::\s*\\<open>(.*?)\\<close>", header.replace(r"\<Rightarrow>", "->"))
        rows = re.findall(r"\\<open>(.+?)\\<close>", block)
    declared = re.findall(r"^val (\w+) : (?:forall [^.]+\. )?(.+)$", source, re.M)
    expected = {(name, re.sub(r"list ('\w+)", r"\1 list", typ)) for name, typ in declared}
    actual = {(name, " ".join(typ.split())) for name, typ in signatures}
    if not expected or actual != expected:
        raise ValueError(f"expected signatures {expected}, got {actual}")
    tokens = {"T": "true", "F": "false"} if hol else {"True": "true", "False": "false", "#": "::"}
    for row in rows:
        left, right = row.split("=")
        right = right.strip()
        if right.startswith("(") and right.endswith(")"):
            right = right[1:-1]
        yield " ".join(tokens.get(t, t) for t in (left + " = " + right).split())


def check(work, src, case, files, target):
    folder = work / f"{case}-{target}"
    folder.mkdir()
    for name, body in files:
        (folder / name).write_bytes(body.encode())
    args = [src / "bin/lem", "-" + target, "-wl_pat_exh", "err", "-auxiliary_level", "all"]
    result = subprocess.run(args + [name for name, _ in files], cwd=folder, text=True,
                            env=dict(os.environ, LEMLIB=str(src / "library")), capture_output=True)
    error = {"bad": "Type error: type mismatch", "missing": "missing patterns '_ false'"}.get(case)
    if error:
        if result.returncode != 1 or 'File "client.lem"' not in result.stderr or error not in result.stderr:
            raise ValueError(f"{folder.name}: expected {error}, got {result.stderr}")
        return {"rejected": error}
    if result.returncode:
        raise ValueError(f"{folder.name}: {result.stderr}")
    hol = target == "hol"
    for name, body in files:
        stem = Path(name).stem if hol else Path(name).stem.capitalize()
        suffix = "Script.sml" if hol else ".thy"
        wanted = re.findall(r"^(?:let rec|and) (.+)$", body, re.M)
        found = list(printed((folder / (stem + suffix)).read_text(), hol, body))
        if not wanted or found != wanted:
            raise ValueError(f"{folder.name}/{name}: expected {wanted}, got {found}")
        aux = (folder / (stem + "Auxiliary" + suffix)).read_text()
        if ("cheat (* the termination proof *)" if hol else "by lexicographic_order") not in aux:
            raise ValueError(f"{folder.name}/{name}: unexpected termination script")
    return {p.name: sha256(p.read_bytes()).hexdigest() for p in sorted(folder.iterdir())}


def replay(work, remote):
    src = fetch(work, remote)
    run("make", "bin/lem", cwd=src)
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Tests")
    cases = json.loads(run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                           "--run", HERE / "recursion/Supplied.lean"))
    return dict(lem=REV, silmaril=run("git", "rev-parse", "HEAD", text=True).strip(),
                printers={f"{k}-{t}": check(work, src, k, files, t) for k, files in cases for t in ("hol", "isa")})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp), str(args.repository.resolve()) if args.repository else URL), indent=2))
