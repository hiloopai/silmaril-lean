#!/usr/bin/env python3
"""Check OCaml Light relation requests, generated symbols and least interpretations."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import HERE, URL, fetch, run
from checkpoint import compiled_standard
from coverage import driver_environment, reference


def symbols(printed):
    mod = printed.split("module Caml_typedef = struct\n", 1)[1]
    rows = re.findall(r"^  val (\w+) : ([^\n]*(?:\n {4,}[^\n]*)*)", mod[mod.index("  val JdomEB :"):], re.M)
    vals = {name: " ".join(ty.split()).split(" -> ") for name, ty in rows}
    if len(rows) != len(vals):
        raise ValueError("duplicate printed symbols")
    return vals


def inventory(report, printed):
    """Names, requests and *direct* child fields only. This does not check hidden recursive calls."""
    heads = {}
    rules = []
    groups = set()
    for line in report.splitlines():
        kind, *rest = line.split()
        if kind == "member":
            site, name, wit, chk, mode = rest
            if name in heads or mode != "0" or (wit == "-") != (chk == "-"):
                raise ValueError(f"unexpected relation requests at {site}")
            heads[name] = (wit, chk)
            groups.add(int(site))
        elif kind == "rule":
            rules.append(rest)
        else:
            raise ValueError(f"unknown row {kind}")
    ws = {w for w, _ in heads.values() if w != "-"}
    if (len(groups), len(heads), len(ws), len(rules)) != (46, 53, 38, 310):
        raise ValueError("incomplete request inventory")
    mod = printed.split("module Caml_typedef = struct\n", 1)[1]
    if set(re.findall(r"^  type (\w*witness)\b", mod, re.M)) != ws:
        raise ValueError("different witness types")
    vals = symbols(printed)
    if len(vals) != len(heads) + len(ws) + 173:
        raise ValueError("unexpected generated symbols")
    for name, (wit, chk) in heads.items():
        if vals.pop(name)[-1] != "bool":
            raise ValueError(f"wrong result on {name}")
        if chk != "-":
            arg, result = vals.pop(chk)
            if arg != "Caml_typedef." + wit or not result.startswith("Maybe.maybe "):
                raise ValueError(f"wrong checker on {name}")
    for name, head, size, *deps in rules:
        if heads[head][0] == "-":
            continue
        fields = vals.pop(name + "_witness")
        tail = ["Caml_typedef." + heads[j][0] for j in [*deps, head]]
        if fields[int(size):] != tail:
            raise ValueError(f"different direct children of {name}")
    if vals:
        raise ValueError("unaccounted generated keys")
    return heads, rules


def complete_tables(work, lines, lem, flag, env, report, printed):
    """Ask for missing binder types in a scratch copy. Only the original file is linked."""
    heads, rules = inventory(report, printed)
    companion = work / "fields" / "caml_typedef.lem"
    companion.parent.mkdir(exist_ok=True)
    source = b"".join(lines).decode("utf-8")
    for name, (wit, _) in heads.items():
        if wit == "-":
            pattern = r"^(\[" + re.escape(name) + r" : [^\n]* -> bool)\]$"
            source, n = re.subn(pattern, rf"\1 witness type {name}_fields;]", source, flags=re.M)
            if n != 1:
                raise ValueError(f"expected one predicate-only header for {name}")
    companion.write_text(source, encoding="utf-8")
    extended = run(lem, flag, "-print_env", "-wl", "ign", "-outdir", companion.parent,
                   companion, cwd=work, env=env, text=True)
    vals, extra = symbols(printed), symbols(extended)
    proposals = []
    for name, head, size, *_ in rules:
        table = extra if heads[head][0] == "-" else vals
        fields = table[name + "_witness"]
        if len(fields) <= int(size):
            raise ValueError(f"incomplete binder proposal for {name}")
        ty = " -> ".join(fields[:int(size)] + ["bool"]).replace("Caml_typedef.", "")
        proposals.append(f"val {name} : {ty}\n")
    expected = [f"val {name} : {' -> '.join(ty)}\n" for name, ty in vals.items()]
    return "".join(sorted(expected)), "".join(proposals)


def checker_client(work, source, lem, flag, target, env):
    """The pin permits taking a witness as input but not naming its constructor in an expression."""
    cmd = [lem, flag, "-wl", "ign", "-outdir", work, source, HERE / "indreln/idxsub.lem"]
    run(*cmd, cwd=work, env=env)
    emitted = work / ("idxsubScript.sml" if target == "hol" else "Idxsub.thy")
    if not emitted.is_file():
        raise ValueError(f"missing {target} checker client")
    for client, ctor in [("idxsub_client", "JTinxsub_tuple_witness"), ("domain_client", "JdomE_cons_witness")]:
        result = subprocess.run([*cmd, HERE / f"indreln/{client}.lem"],
                                cwd=work, env=env, capture_output=True, text=True)
        diagnostic = f"unbound variable for targets {{{target}}}: {ctor}"
        if result.returncode == 0 or diagnostic not in result.stderr:
            raise ValueError(f"unexpected {target} availability of {ctor}")


def separate(driver, inputs, report, env):
    """Require 46 distinct installation lines in the independent request inventory's order."""
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Indreln.Source.Separate.Whole.Tests")
    run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
        HERE / "indreln/Separate.lean", env=env)
    expected = list(dict.fromkeys(int(line.split()[1]) for line in report.splitlines() if line.startswith("member ")))
    out = run(*driver, "--separate", *inputs, text=True, env=env)
    for flag, result in zip(["-hol", "-isa"], out.splitlines(), strict=True):
        target, *lines = result.split()
        if target != flag or len(expected) != 46 or list(map(int, lines)) != expected:
            raise ValueError(f"different OCaml Light installation schedule on {flag}")
    return expected


def replay(work, remote, count, full):
    src = fetch(work, remote)
    root = "examples/ocaml_light/caml_typedef.lem"
    lines = (src / root).read_bytes().splitlines(keepends=True)
    focus = work / "caml_typedef.lem"
    pre = lines[:304]
    kind = lines[1251:1257]
    shifts = lines[1275:1321]
    end, constructors = {2: (1550, 11), 4: (1605, 17), 5: (1617, 18)}[count]
    before = pre + (kind if count >= 5 else []) + (shifts if count >= 4 else [])
    focus.write_bytes(b"".join(before + lines[1475:end]))
    selected = ["JdomE"] + (["Jlookup_EB", "Jidx_bound"] if count >= 4 else [])
    if count >= 5:
        selected.append("JTtps_kind")
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Indreln.Source.Chain.Tests",
        "+Silmaril.Logic.Lem.Indreln.Source.Chain.Nominal",
        "+Silmaril.Logic.Lem.Indreln.Source.Adapter.Result.GroupingTests",
        "+Silmaril.Logic.Lem.Indreln.Source.Mapped.Tests",
        "+Silmaril.Logic.Lem.Indreln.Source.Mapped.Syntax.Tests",
        "+Silmaril.Logic.Lem.Indreln.Source.Mapped.Whole.Tests",
        "+Silmaril.Logic.Lem.Indreln.Source.Separate.Standard",
        "+Silmaril.Logic.Lem.Indreln.Source.Separate.Whole.Thms")
    lean = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    report = run(*lean, "--run", HERE / "indreln/Requests.lean", src / root, text=True)
    env = dict(os.environ, LEMLIB=str(src / "library"))
    run("make", "bin/lem", cwd=src)
    lem = src / "bin/lem"
    expected = []
    names = None
    complete = []
    for flag, target in [("-hol", "hol"), ("-isa", "isabelle")]:
        tables = []
        for path in [src / root, focus]:
            checked, _ = reference(src, str(path), target)
            modules = checked.get("modules", [])
            if not checked.get("emitted") or len(set(modules)) != 18 or "Caml_typedef" not in modules:
                raise ValueError(f"incomplete pinned {target} environment")
            if names is not None and modules != names:
                raise ValueError("different import closures")
            names = modules
            printed = run(lem, flag, "-print_env", "-wl", "ign", "-outdir", work, path, cwd=work, env=env, text=True)
            if path == src / root:
                if full:
                    complete.append(complete_tables(work, lines, lem, flag, env, report, printed))
                    checker_client(work, path, lem, flag, target, env)
                else:
                    inventory(report, printed)
            rows = re.findall(r"^  val (\w+_witness : [^\n]*(?:\n {4,}[^\n]*)*)", printed, re.M)
            rows = [row for row in rows if row.startswith(tuple(selected))]
            tables.append(sorted(flag + " " + " ".join(r.split()) for r in rows))
        if len(set(tables[0])) != constructors or tables[0] != tables[1]:
            raise ValueError("different or incomplete constructor tables")
        expected.extend(tables[0])

    print("Matched 53 predicates, all 38 witness/checker requests and the direct child fields "
          "of 173 constructors. No modes were requested.", flush=True)
    # The pin emits repeated OCaml shiftt bindings. Run the independent groups without shift or lookup.
    focus.write_bytes(b"".join(pre + kind + lines[1475:1550] + lines[1582:1617]))
    run("make", "-C", "library", "ocaml-libs", cwd=src, env=env)
    run("make", "-C", "ocaml-lib", "extract_zarith", cwd=src)
    lib = src / "ocaml-lib/_build_zarith"
    run(lem, "-ocaml", "-wl", "ign", focus.name, cwd=work, env=env)
    (work / "domain.ml").write_bytes((HERE / "indreln/domain.ml").read_bytes())
    run("ocamlfind", "ocamlopt", "-package", "zarith", "-linkpkg", "-I", lib, "-I", lib / "num_impl_zarith",
        lib / "extract.cmxa", "caml_typedef.ml", "domain.ml", "-o", "domain", cwd=work)
    run(work / "domain", cwd=work)
    print("Pinned OCaml passed all ten domain, index and kind observations.", flush=True)

    # A failed compiler invocation alone is not evidence of either specific defect.
    focus.write_bytes(b"".join(pre + lines[1926:1978]))
    for path, diagnostic in [(src / root, r"shiftt.*bound several times"),
                             (focus, r"Unbound value.*jTidxsub")]:
        run(lem, "-ocaml", "-wl", "ign", "-outdir", work, path, cwd=work, env=env)
        result = subprocess.run(["ocamlfind", "ocamlopt", "-package", "zarith", "-I", lib,
                                 "-I", lib / "num_impl_zarith", "-c", "caml_typedef.ml"],
                                cwd=work, capture_output=True, text=True)
        if result.returncode == 0 or not re.search(diagnostic, result.stderr):
            raise ValueError(f"unexpected compilation result for {path.name}")
    print("Confirmed repeated shiftt and unbound jTidxsub in the two OCaml emissions.", flush=True)

    inputs = [src / root, *(src / "library" / (m.lower() + ".lem") for m in names if m != "Caml_typedef")]
    env = driver_environment(work)
    driver = [*lean, *compiled_standard(work), "--run", HERE / "indreln/Chain.lean"]
    out = run(*driver, str(count), *inputs, text=True, env=env)
    if sorted(out.splitlines()) != sorted(expected):
        raise ValueError("installed constructors differ from the pinned environments")
    print(f"Both selections linked {count} groups with all 17 imports and matched {constructors} constructor schemes.")
    if count >= 4:
        print("Both selections linked 15 original reduction and store rules in four groups.")
    if full:
        if complete[0] != complete[1]:
            raise ValueError("different generated schemes or binder types across selections")
        paths = [work / "symbols.lem", work / "hints.lem"]
        for path, text in zip(paths, complete[0]):
            path.write_text(text, encoding="utf-8")
        out = run(*driver, "--full", *paths, *inputs, text=True, env=env)
        if out.splitlines() != ["-hol 310 264", "-isa 310 264"]:
            raise ValueError("incomplete OCaml Light link")
        print("The interval control checked 310 clauses and 264 schemes on both selections.")
        print("The mapped Whole reader accepted 724 + 36 + 48 original operands at three installations on each target.")
        print("The combined reader accepted all 1,306 relation operands in their 16 issued jobs on each target.")
        separate(driver, [*paths, *inputs], report, env)
        print("Both selections installed all 46 original groups separately and matched the same 264 schemes.")
        print("The Whole reader with pinned input laws matched all 1,306 operands at the 46 original sites.")
        print("JdomE accepted the two correct children and rejected each wrong second tuple component.")
        print("Matched all 38 checker groupings and ran four JTidxsub observations on each selection.")
        print("Pinned Lem emitted the witness-taking client and rejected both constructor clients on both targets.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--remote", default=URL, help="repository containing the Lem pin")
    parser.add_argument("--groups", type=int, choices=[2, 4, 5], default=2,
                        help="end the witness interval at domain, index or kind")
    parser.add_argument("--full", action="store_true", help="also check the original separate sites and the mapped interval")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        replay(Path(tmp), args.remote, args.groups, args.full)
