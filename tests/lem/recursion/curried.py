"""Check curried clause clients against the pinned Lem compiler and inspect both printers."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check import HERE, REV, URL, fetch, run


def outputs(folder, hol):
    # Require the written order, including the import and the changing accumulator.
    groups = {
        "flip": ["r (x :: xs)=", "right xs (flags$turn r)", "[] flag=", "b []=", "left k tl"],
        "reduce": ["op [] init=", "reduce f tl (f acc elem)"],
        "plain": ["flag []=", "toggle (if k then b else T) ys"],
    } if hol else {
        "flip": ["r (x # xs) =", "right xs (Flags.turn r)", "[] flag =", "b [] =", "left k tl1"],
        "reduce": ["op1 [] init =", "reduce f tl1 (f acc1 elem)"],
        "plain": ["flag [] =", "toggle (if k then b else True) ys"],
    }
    for group, clauses in groups.items():
        name = group if hol else group.capitalize()
        suffix = "Script.sml" if hol else ".thy"
        text = (folder / (name + suffix)).read_text()
        start = text.index("Defn.Hol_multi_defns" if hol else "function (sequential,domintros)")
        for clause in clauses:
            start = text.index(clause, start) + len(clause)
        aux = (folder / (name + "Auxiliary" + suffix)).read_text()
        proof = "cheat (* the termination proof *)" if hol else "by lexicographic_order"
        if proof not in aux:
            raise ValueError(f"unexpected termination script for {group}")
    return {p.name: sha256(p.read_bytes()).hexdigest() for p in sorted(folder.iterdir())}


def check_clients(work, src, files):
    env = dict(os.environ, LEMLIB=str(src / "library"))
    results = {}
    for case in ("signed", "unsigned", "mono-left", "mono-right", "poly-left", "poly-right"):
        group = dict(files)
        if case == "unsigned":
            for file in ("flip.lem", "reduce.lem"):
                group[file] = re.sub(r"(?m)^val .*", "", group[file])
        elif "-" in case:
            mode, missing = case.split("-")
            group["flip.lem"] = re.sub(rf"(?m)^val {missing} .*", "", group["flip.lem"])
            if mode == "mono":
                group["flip.lem"] = group["flip.lem"].replace("forall 'a. ", "").replace("list 'a", "list bool")
                group["client.lem"] = group["client.lem"].replace("[[false]; [true]; []]", "[false; true; false]")
        for name, text in group.items():
            (work / name).write_bytes(text.encode())
        for backend in ("hol", "isa"):
            label = f"{case}-{backend}"
            folder = work / label
            folder.mkdir()
            r = subprocess.run([src / "bin/lem", "-" + backend, "-wl", "ign", "-auxiliary_level", "all",
                                "-outdir", folder, *group], cwd=work, env=env, capture_output=True, text=True)
            if case.startswith("poly-"):
                if r.returncode != 1 or 'File "client.lem"' not in r.stderr or "Type error: type mismatch" not in r.stderr:
                    raise ValueError(f"{label} expected a type error in the client, got {r.stderr}")
                results[label] = "client type error"
            else:
                if r.returncode:
                    raise ValueError(f"{label}: {r.stderr}")
                results[label] = outputs(folder, backend == "hol")
    return results


def replay(work, remote):
    src = fetch(work, remote)
    run("make", "bin/lem", cwd=src)
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Recursion.Spine.Mutual.Tests")
    files = json.loads(run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                           "--run", HERE / "recursion/Curried.lean"))
    return dict(lem=REV, silmaril=run("git", "rev-parse", "HEAD", text=True).strip(),
                sources={k: sha256(v.encode()).hexdigest() for k, v in files},
                printers=check_clients(work, src, files))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp), str(args.repository.resolve()) if args.repository else URL), indent=2))
