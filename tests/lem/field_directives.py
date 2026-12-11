#!/usr/bin/env python3
"""Compare the linked field examples with all three printers of the pinned Lem compiler."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check import HERE, REV, URL, fetch, run


def check_calls(folder, stem, labels, hol, isa, ocaml):
    for filename, pattern, expected in [
        (f"{stem}AuxiliaryScript.sml", r'lem_assertion "(\w+)" ``([^`]+)``', hol),
        (f"{stem.capitalize()}Auxiliary.thy", r'lemma (\w+) :\s*"([^"]+)"', isa),
        (f"{stem}Auxiliary.ml", r'run_test "(\w+)" [^\n]+ \(\n([^\n]+)\n\)', ocaml),
    ]:
        text = (folder / filename).read_text(encoding="utf-8")
        calls = [(label, " ".join(expr.split())) for label, expr in re.findall(pattern, text)]
        if calls != list(zip(labels, expected)):
            raise SystemExit(f"wrong function or field calls in {filename}: {calls}")


def replay(work, src):
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Directives.Linker.Field.Tests",
        "+Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Tests",
        "+Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Mixed",
        "+Silmaril.Logic.Lem.Directives.Linker.Field.Whole.SupplementTests")
    pairs, imported, grouped, quoted, mixed, nominal = json.loads(run(
        "lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
        "--run", HERE / "directives/Fields.lean"))

    def emit(label, files, error=None):
        folder = work / label
        folder.mkdir()
        for name, source in files:
            (folder / name).write_text(source, encoding="utf-8")
        result = subprocess.run([src / "bin/lem", "-wl", "ign", "-hol", "-isa", "-ocaml",
                                 *(n for n, _ in files)], cwd=folder, capture_output=True, text=True,
                                env=dict(os.environ, LEMLIB=str(src / "library")))
        if error is None:
            result.check_returncode()
        elif result.returncode != 1 or error not in result.stderr:
            raise SystemExit(f"expected {error!r} in {label}, got {result.stderr}")
        return folder

    folder = emit("projection", pairs)
    for path, equation in [
        ("pairsScript.sml", r"\(\({fn}:row -> bool\) r=\s+\(r\.{slot}\)\)"),
        ("Pairs.thy", r"\b{fn} r = \(\({slot}\s+r\)\)"),
        ("pairs.ml", r"\blet {fn} r:bool=\s+\(r\.{slot}\)"),
    ]:
        text = (folder / path).read_text(encoding="utf-8")
        for fn, slot in [("readField", "flag"), ("candidate", "other")]:
            if not re.search(equation.format(fn=fn, slot=slot), text):
                raise SystemExit(f"unexpected {fn} in {path}")

    # The two examples we execute contain only our own definitions.
    (folder / "observe.ml").write_text('#use "pairs.ml";;\n'
                                       'Printf.printf "%b %b" (readField v) (candidate v);;\n')
    if run("ocaml", "observe.ml", cwd=folder) != b"true false":
        raise SystemExit("the two OCaml projections did not separate")

    folder = emit("import", imported)
    for path, init, update in [
        ("clientScript.sml", "base$flag := T", "base$flag := F"),
        ("Client.thy", "Base.flag = True", "Base.flag := False"),
        ("client.ml", "Base.flag = true", "Base.flag = false"),
    ]:
        text = (folder / path).read_text(encoding="utf-8")
        if init not in text or update not in text:
            raise SystemExit(f"wrong construction or update in {path}")

    folder = emit("mixed", mixed)
    check_calls(folder, "use", ("ordinary", "projected"),
                ("I T", r"(<| echo := (\ x . F) |>).echo T"),
                ("id True", r"(echo ((| echo = ((\<lambda> x . False)) |))) True"),
                ("echo true", "({ echo = (fun x -> false) }).echo true"))

    folder = emit("nominal", nominal)
    check_calls(folder, "client", ("slot", "candidate"),
                ("v.flag", "descend v.root"), ("(flag v)", "descend(root v)"),
                ("v.flag", "descend v.root"))
    (folder / "observe.ml").write_text('#mod_use "forest.ml";;\n#mod_use "client.ml";;\n'
                                       'open Forest;;\n'
                                       'Printf.printf "%b %b" Client.v.flag (descend Client.v.root);;\n')
    if run("ocaml", "observe.ml", cwd=folder) != b"true false":
        raise SystemExit("the OCaml projection and recursive candidate did not separate")

    emit("quoted", quoted)
    emit("grouped", grouped)
    [(filename, source)] = grouped
    emit("flat", [(filename, source.replace("r.alt x", "r.flat x"))], "type mismatch")

    [(filename, original)] = pairs
    for label, old, new, error in [
        ("type", "alias r = r.other", "alias r = r", "type mismatch"),
        ("cycle", "alias r = r.other", "alias r = r.flag", "Circular target definition"),
        ("restricted", "declare ascii", "declare {hol} ascii", "unbound name: alias"),
        ("duplicate", "let v =", "declare hol target_rep field flag r = false\nlet v =", "already been given"),
        ("kind", "field alias", "function alias", "unbound name: alias"),
        ("absent", "field flag", "field missing", "unbound name: missing"),
    ]:
        emit(label, [(filename, original.replace(old, new))], error)
    print(f"Lem {REV}. Three printers, OCaml values, imported fields, mixed calls, "
          "a recursive candidate and seven diagnostics agree.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path, help="optional local Lem repository")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, str(args.repository.resolve()) if args.repository else URL)
        run("make", "bin/lem", cwd=src)
        replay(work, src)
