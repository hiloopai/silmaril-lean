"""Replay the signed, ordered recursive groups using pinned Lem."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check import HERE, REV, URL, fetch, run


def compare_group(theory):
    header, block = theory.split("function (sequential,domintros)", 1)[1].split(" where ", 1)
    types = re.findall(r"(\w+)\s*::\s*\\<open>(.*?)\\<close>", header, re.S)
    signatures = {name: [" ".join(t.split()) for t in ty.split(r"\<Rightarrow>")] for name, ty in types}
    tail = ["bool", "'a", "((bool),_)vector", "bool"]
    expected_types = {"leftalias": ["'a Has_class", "_ C_class", *tail],
                      "tickright": ["_ C_class", "'a Has_class", *tail]}
    if len(types) != 2 or signatures != expected_types:
        raise ValueError(f"unexpected Isabelle signatures {types}")
    rows = re.findall(r"\\<open>(.+?)\\<close>", block, re.S)
    actual = [" ".join(row.replace("dict_Mutual_", "").split()) for row in rows]
    expected = [
        "leftalias Has_a C_n True x _ = ( (keep_method Has_a) x )",
        "tickright C_n Has_a True _ xs = ( (test_method C_n) (xs :: (bool, ''n) vector))",
        "leftalias Has_a C_n _ x xs = ( tickright C_n Has_a True x xs )",
        "tickright C_n Has_a _ x xs = ( leftalias Has_a C_n True x xs )",
    ]
    if actual != expected:
        raise ValueError(f"unexpected Isabelle rows {actual}")
    return actual


def replay(folder, remote):
    src = fetch(folder, remote)
    run("make", "bin/lem", cwd=src)
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Tests")
    fixtures = dict(json.loads(run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                                   "--run", HERE / "recursion/Ordered.lean")))
    for name in ("mutual", "client", "smaller"):
        (folder / f"{name}.lem").write_bytes(fixtures[name].encode())

    def compile_files(target, files, error=None):
        proc = subprocess.run([src / "bin/lem", "-" + target, "-wl", "err", "-auxiliary_level", "none", *files],
                              cwd=folder, env=dict(os.environ, LEMLIB=str(src / "library")),
                              capture_output=True, text=True)
        if error is None:
            if proc.returncode:
                raise ValueError(proc.stderr)
        elif proc.returncode != 1 or error not in proc.stderr:
            raise ValueError(f"expected {error}, got {proc.stderr}")

    compile_files("isa", ["mutual.lem", "client.lem", "smaller.lem"])
    rows = compare_group((folder / "Mutual.thy").read_text())
    if not all((folder / name).is_file() for name in ("Client.thy", "Smaller.thy")):
        raise ValueError("missing importing theory")
    unsupported = "unimplemented feature Recursive function with nvars"
    for target in ("hol", "ocaml"):
        compile_files(target, ["mutual.lem"], unsupported)
    original = fixtures["mutual"]
    if fixtures["fixed"] == original or fixtures["fixed"] != original.replace("xs : vector bool ''n", "xs : vector bool 1"):
        raise ValueError("unexpected control input")
    (folder / "mutual.lem").write_bytes(fixtures["fixed"].encode())
    compile_files("isa", ["mutual.lem"], "unsatisfied type class constraint:\n    (Mutual.C 1)")
    return dict(lem=REV, sources={k: sha256(v.encode()).hexdigest() for k, v in fixtures.items()},
                rows=rows, imports=["Client", "Smaller"], hol=unsupported, ocaml=unsupported,
                fixed="rejected Mutual.C 1")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp), str(args.repository.resolve()) if args.repository else URL), indent=2))
