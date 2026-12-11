#!/usr/bin/env python3
"""Replay pinned option, sum, function and tuple libraries on both prover targets."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check import HERE, REV, ROOT, URL, fetch, run
from coverage import TARGETS, reference

ROOTS = ("maybe", "maybe_extra", "either", "function", "function_extra", "tuple")
CLIENTS = HERE / "library" / "structural"
BASE = "Silmaril.Logic.Lem.Library.Structural."

# These instances belong to separate clients. No dependency text is patched.
EQ_NAT = """open import Bool Basic_classes Num Function
instance (Eq nat)
  let (=) x y = (natLessEqual x y) && (natLessEqual y x)
  let (<>) x y = not ((natLessEqual x y) && (natLessEqual y x))
end
"""
EQ_LIST = """open import Bool Basic_classes List Either
val same : forall 'a. ('a -> 'a -> bool) -> list 'a -> list 'a -> bool
let rec same eq l r = match l with
  | [] -> (match r with [] -> true | _ -> false end)
  | x::xs -> (match r with y::ys -> eq x y && same eq xs ys | _ -> false end)
end
instance forall 'a. Eq 'a => (Eq (list 'a))
  let (=) = same (=)
  let (<>) x y = not (same (=) x y)
end
"""


def source(src, stem, *ranges, compact=False):
    name = stem + ".lem"
    raw = (src / "library" / name).read_bytes().decode()
    if not ranges:
        return [name, raw]
    # Retain each selected line verbatim. Preserve original diagnostic line
    # numbers for standalone slices. Proof literals omit intervening lines.
    text = "".join(line if any(a <= i <= b for a, b in ranges) else "" if compact else "\n"
                   for i, line in enumerate(raw.splitlines(keepends=True), 1))
    return [name, text.removesuffix("\n") if compact else text]


def literals(src):
    def take(name, *ranges):
        return source(src, name, *ranges, compact=True)

    return (
        [[take("function", (i, i + 1))] for i in (15, 27, 38, 50, 56, 64, 74, 77)]
        + [[take("tuple", (i, i + 1))] for i in (15, 30, 48, 62, 80)]
        + [[take("tuple", (80, 80), (83, 83))],
           [take("bool", (15, 19)), take("basic_classes", (55, 55)), take("function", (5, 5)),
            take("maybe", (9, 9), (15, 17), (102, 106), (110, 110), (115, 119), (123, 123))],
           [take("maybe", (15, 17), (83, 87), (102, 106), (115, 119), (137, 141))],
           [take("either", (16, 18), (89, 93), (100, 104), (112, 116))],
           [take("maybe", (15, 17), (36, 43))],
           [take("either", (16, 18), (40, 47))],
           [take("maybe", (15, 17), (83, 87), (159, 160), (180, 181))],
           [take("maybe", (15, 17)), take("basic_classes", (7, 7)), take("assert_extra", (17, 17)),
            take("maybe_extra", (8, 8), (14, 15))],
           [take("maybe", (15, 17)), take("bool", (7, 7)), take("basic_classes", (7, 7)),
            take("num", (10, 10)), take("function", (7, 7)), take("function_extra", (3, 3), (5, 6), (36, 39))]]
    )


def batches(src):
    def take(name, *ranges):
        return source(src, name, *ranges)

    def client(text):
        return ["client.lem", text]

    # Use the upstream compiler's printed module environment for the import
    # closure. Do not reconstruct imports with a regex or add unused modules.
    cases = {}
    for stem in ROOTS:
        closures = []
        for target in TARGETS:
            r, _ = reference(src, "library/" + stem + ".lem", target)
            if not r.get("emitted") or stem.capitalize() not in r["modules"]:
                raise SystemExit(f"{stem} failed upstream on {target}: {r}")
            closures.append(r["modules"])
        if closures[0] != closures[1]:
            raise SystemExit(f"unexpected target-dependent library imports for {stem}")
        cases["whole/" + stem] = [take(n.lower()) for n in closures[0]]

    basic = [take("bool"), take("basic_classes", (5, 7), (22, 25), (86, 86), (275, 278),
                                (313, 314), (323, 326))]
    fn = take("function")
    tu = [(7, 21), (30, 36), (48, 54), (62, 68), (80, 81), (84, 85)]
    ma = [(7, 32), (36, 43), (83, 91), (102, 109), (115, 122), (137, 143), (159, 165), (180, 185)]
    ei = [(9, 32), (40, 47), (89, 95), (100, 106), (112, 120), (128, 143), (148, 149), (154, 155)]
    part = basic + [take("tuple", *tu), take("list", (34, 40)), take("either", *ei)]
    higher = part + [fn, take("maybe", *ma), take("assert_extra"), take("maybe_extra")]
    num = take("num", (10, 12), (33, 35), (52, 65), (85, 87), (233, 241), (252, 252),
               (261, 264), (292, 320), (331, 339))

    ordering = [take("bool"), take("basic_classes", (5, 5), (86, 86), (263, 265), (280, 289)),
                fn, take("tuple", (7, 7)), take("list", (14, 14)),
                take("maybe", (9, 9), (15, 17), (60, 69)),
                take("either", (12, 12), (16, 18), (59, 69))]

    for stem, deps in (("higher", higher), ("partition", part), ("ordering", ordering)):
        text = (CLIENTS / (stem + ".lem")).read_text()
        (src / "client.lem").write_text(text)
        for target in TARGETS:
            r, _ = reference(src, "client.lem", target)
            if not r.get("emitted"):
                raise SystemExit(f"upstream client {stem} failed on {target}: {r}")
        cases["client/" + stem] = deps + [client(text)]
    cases["scope"] = higher + [client("import Maybe\nlet x = isJust (Maybe.Just true)")]
    cases["slice/tuple"] = basic + [take("tuple", *tu, (23, 24), (40, 41), (73, 73), (87, 87))]
    m = ma + [(35, 35), (44, 44), (49, 57), (93, 96), (112, 113), (125, 126), (150, 153),
              (171, 173), (191, 193)]
    cases["slice/maybe"] = basic + [fn, take("maybe", *m)]
    e = ei + [(39, 39), (48, 48), (54, 57), (71, 77), (97, 98), (108, 109), (122, 125)]
    cases["slice/either"] = part[:-1] + [take("either", *e)]
    cases["client/list"] = part + [client(EQ_LIST + take("either", (145, 145), (151, 151), (158, 158))[1])]
    cases["client/nat"] = basic + [num, fn, client(EQ_NAT + take("function_extra", (15, 17), (26, 30))[1])]

    # Probe the remaining assertions independently of whole-library blockers.
    cases["probe/curry"] = basic + [take("tuple", *tu, (56, 56))]
    cases["probe/bind"] = basic + [fn, take("maybe", *m, (194, 194))]
    cases["probe/pattern"] = part[:-1] + [take("either", *e, (79, 82))]
    for stem, lines in (("const", (19, 21)), ("comb", (23, 24))):
        cases["probe/" + stem] = basic + [num, fn, client(EQ_NAT + take("function_extra", lines)[1])]
    return cases


def verify(name, sources, result):
    if name == "scope":
        if result != dict(error='unbound value "isJust"', file="client.lem", line=2):
            raise SystemExit(f"expected an unqualified import error, got {result}")
        return "rejected unqualified isJust"
    if "error" in result:
        message = f"{result['file']}:{result['line']} {result['error']}"
        if name.startswith("whole/"):
            return "blocked at " + message
        raise SystemExit(f"{name} failed at {message}")
    if result["order"] != len(sources):
        raise SystemExit(f"import count differs for {name}")
    if name.startswith("whole/"):
        return "linked (claims unevaluated)"
    false = {"missing", "mne", "ene", "right", "curry"} if name == "client/higher" else set()
    expected = sorted(([Path(file).stem.capitalize(), label], file != "client.lem" or label not in false)
                      for file, text in sources for label in re.findall(r"^assert (\w+)\s*:", text, re.M))
    actual = sorted((key, value) for key, value in result["claims"])
    count = sum(key[0] != "Bool" for key, _ in expected)
    if not count or actual != expected:
        raise SystemExit(f"unexpected claim results in {name}: {actual}")
    return f"{count} non-Bool assertions matched"


def kernel_maybe(work, src):
    """Certify the entire Maybe file with exact dependency slices on both selections."""
    files = [
        source(src, "bool", (15, 19), (35, 39), (58, 62), (105, 110), compact=True),
        source(src, "basic_classes", (5, 5), (22, 25), (55, 55), (62, 63), (70, 73),
               (77, 78), (86, 86), (132, 133), (137, 140), (142, 148), (263, 265),
               (275, 278), compact=True),
        source(src, "function", (15, 16), compact=True),
        source(src, "maybe"),
    ]
    text = files[-1][1]
    names = re.findall(r"^assert (\w+)\s*:", text, re.M)
    lemmas = re.findall(r"^lemma (\w+)\s*:", text, re.M)
    if len(names) != 23 or len(set(names)) != 23 or lemmas != [
            "isJustNothing", "fromMaybe", "maybe_map", "maybe_bind"]:
        raise SystemExit("unexpected claims in the pinned Maybe file")
    labels = json.dumps([["Maybe", name] for name in names])
    inputs = ",\n".join(f"{json.dumps(f)} => {json.dumps(s, ensure_ascii=False)}" for f, s in files)
    # Share the parse certificate across both target checks and release
    # the parser's kernel memory before starting the denotation proofs.
    path = work / "OriginalMaybe.lean"
    path.write_text(f"""module
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation
@[expose] public section
namespace Silmaril.Logic.Lem.OriginalMaybe
open scoped Shallow
set_option maxRecDepth 131072
def names : List Elaboration.Key := {labels}
def parsed := lem_files% [{inputs}]
end Silmaril.Logic.Lem.OriginalMaybe
""", encoding="utf-8")
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Shallow.MaybeClaims")
    lean = ["lake", "env", "lean", "-s", "524288", "-DautoImplicit=false", "-DwarningAsError=true"]
    subprocess.run([*lean, f"--root={work}", "-o", path.with_suffix(".olean"), path], check=True, cwd=ROOT)
    search = os.pathsep.join(filter(None, [str(work), os.getenv("LEAN_PATH")]))
    subprocess.run([*lean, CLIENTS / "MaybeAssertions.lean"], check=True, cwd=ROOT,
                   env=dict(os.environ, LEAN_PATH=search))
    print("Lean proved 23 assertions and 4 lemmas per selection in the original Maybe file with sliced imports")


def check(work, remote, report, prove_maybe=False):
    src = fetch(work, remote)
    run("make", "bin/lem", cwd=src)
    cases = batches(src)
    print(f"Lem {REV} emitted all six original roots and three clients for both targets")
    path = work / "batches.json"
    path.write_text(json.dumps([[name, [not name.startswith("whole/"), ss]] for name, ss in cases.items()]))
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Standard.Defs",
        *("+" + BASE + mod for mod in ("Combinators", "Tuple", "Equality.Thms", "Maybe.Operations.Thms", "Maybe.Tags.Thms", "Maybe.Selector", "FunctionExtra")))
    output = run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", "--run",
                 HERE / "library" / "Structural.lean", path, text=True)
    inputs, *rows = map(json.loads, output.splitlines())
    for got, want in zip(inputs, literals(src), strict=True):
        if got != want:
            raise SystemExit(f"proof input differs from the pin: expected {want}, got {got}")
    print(f"{len(inputs)} certified source batches matched the pinned lines")
    linked = 0
    for (name, ss), row in zip(cases.items(), rows, strict=True):
        if row["name"] != name:
            raise SystemExit("unexpected replay order")
        row["files"] = [file for file, _ in ss]
        for target in TARGETS:
            print(name, target, verify(name, ss, row[target]))
            linked += name.startswith("whole/") and "error" not in row[target]
    print(f"Standard linked {linked}/{len(ROOTS) * len(TARGETS)} whole import closures")
    if prove_maybe:
        kernel_maybe(work, src)
    if report:
        data = dict(lem=REV, silmaril=run("git", "rev-parse", "HEAD", text=True).strip(),
                    proofInputs=len(inputs), results=rows)
        if prove_maybe:
            data["kernelMaybe"] = dict(targets=TARGETS, assertions=23, lemmas=4, imports="sliced")
        report.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, nargs="?")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--kernel-maybe", action="store_true",
                        help="prove all claims in the complete Maybe file with selected original imports")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), str(args.repository.resolve()) if args.repository else URL, args.report, args.kernel_maybe)
