#!/usr/bin/env python3
"""Replay resolution, directive selection and installation on the pinned Lem corpus."""

import argparse
from collections import Counter
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from check import HERE, REJECTED, ROOT, URL, fetch, run

DATA = HERE / "directives"
TYPE_ERRORS = {
    "library/transform.lem", "tests/ident_backend/basic_pats.lem",
    "tests/ident_backend/classes.lem",
} | {
    f"tests/backends/{name}.lem" for name in (
        "classes", "holtest", "indreln", "ints", "let_rec", "op", "pats-demo",
        "pats2", "record_test", "sets", "typing_problems", "warn",
    )
}


def reference(src, path):
    proc = subprocess.run([src / "src/reference_directives.native", path],
                          cwd=src, text=True, capture_output=True)
    if path in TYPE_ERRORS | REJECTED:
        expected = "Type error" if path in TYPE_ERRORS else "Syntax error"
        if proc.returncode != 1 or expected not in proc.stderr:
            raise SystemExit(f"unexpected reference result for {path}")
        return None
    proc.check_returncode()
    return json.loads(proc.stdout)


def replay(src, work, snapshots):
    manifest = work / "snapshots.json"
    manifest.write_text(json.dumps(list(snapshots.items())))
    result = run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                 "--run", DATA / "Corpus.lean", src, manifest, text=True)
    totals, sizes, unresolved = Counter(), {}, set()
    for (path, rows), line in zip(snapshots.items(), result.splitlines(), strict=True):
        counts = json.loads(line)
        if (counts is None) != (path in REJECTED):
            raise SystemExit(f"unexpected parser result for {path}")
        if counts is None:
            continue
        size, (decls, (installs, misses)) = counts
        sizes[path] = size
        totals.update(nodes=size, directives=decls, installs=installs)
        if rows is None:
            if misses or decls:
                unresolved.add(path)
        else:
            totals.update(compared=decls, files=1, events=sum(map(len, rows)))
    return totals, sizes, unresolved


def probes(src):
    # The original inputs fail upstream type checking. Recover only lookup
    # and selection data from separate copies. Lean always reads the originals.
    f = "library/transform.lem"
    yield f, (src / f).read_text().replace("find = find_non_pure", "find = findNonPure")
    f = "tests/backends/warn.lem"
    yield f, (src / f).read_text().split("(* Unused variables")[0]
    f = "tests/backends/classes.lem"
    prefix = (src / f).read_text().split("let x1 = a")[0]
    yield f, prefix.replace("then 1 else 2", "then (1 : nat) else 2")
    f = "tests/ident_backend/classes.lem"
    prefix = (src / f).read_text().split("let parse_vec s = 0b0000")[0]
    # No final newline, since #0 followed by a complete line is a line directive.
    yield f, prefix + "let parse_vec s = [|#0; #0; #0; #0|] end"


# First line of each required declaration group in library/num.lem.
COMPARISONS = {
    # Opaque type (when needed), equality, strict order and comparison
    "nat": (None, 243, 251, 276),
    "natural": (123, 428, 437, 462),
    "int": (137, 597, 605, 630),
    "int32": (164, 779, 788, 817),
    "int64": (171, 972, 981, 1010),
    "integer": (150, 1170, 1179, 1204),
    "rational": (184, 1367, 1376, 1401),
    "real": (198, 1561, 1569, 1594),
}


def kernel_comparison(src, work, name):
    """Replay the original definitions with any certified full predicate model."""
    def lines(name, ranges):
        text = (src / "library" / name).read_text().splitlines(keepends=True)
        return "".join(line for first, last in ranges for line in text[first - 1:last])

    basic = lines("basic_classes.lem", [(55, 55), (86, 105), (166, 166), (173, 174), (196, 204)])
    ty, eq, less, compare = COMPARISONS[name]
    parts = [(ty, ty)] if ty else []
    parts += [(eq, eq + 1), (less, less), (compare, compare + 1)]
    default = "open import Basic_classes\n" + lines("num.lem", parts)
    num = default + lines("num.lem", [(compare + 2, compare + 2)])
    start = default.encode().rindex(b"defaultCompare")
    # A later link can introduce an opaque type only if its carrier is ready.
    inputs = "sources.val" if ty else "basic"
    reals = "(some (Standard.fullReals t))" if name == "real" else "none"
    proof = work / "Comparison.lean"
    proof.write_text(f"""module

import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import Silmaril.Logic.Lem.Directives.Linker.Fallback.Standard

open Silmaril.Logic.Lem Elaboration Shallow
set_option maxRecDepth 131072
set_option maxHeartbeats 80000000

def sources := lem_files% ["basic_classes.lem" => {json.dumps(basic)}, "num.lem" => {json.dumps(num)}]
def basic := sources.val.take 1
def num := sources.val.drop 1
def withoutOverride := lem_files% ["num.lem" => {json.dumps(default)}]

noncomputable def checked (t : Surface.Target)
    (q : (D : Core.TypeModel) → Standard.Predicates D) : Check Bool :=
  (Standard.prepare t {inputs} (some q) {reals}).bind fun p =>
    (linkFilesWith p.rules p.types p.hooks basic).bind fun b =>
      (linkAfter p.hooks b num).map fun c =>
        let linked : Standard.Linked t _ := ⟨p, _, sources.property, c⟩
        let key := ["Num", "{name}Compare"]
        let constructors := if t == .hol then ["LT", "EQ", "GT"] else []
        let missing := ["Basic_classes", "defaultCompare"]
        let reference (s : Surface.Span) := s.start.file == "num.lem" &&
          s.start.offset == {start} && s.stop.offset == {start + len("defaultCompare")}
        let rejected := match linkAfter p.hooks b withoutOverride.val with
          | .ok _ => false
          | .error e => reference e.span
        let cert := Directives.Linker.Fallback.certificate? linked key
        cert.any (fun site => reference site.bare.body) &&
        b.files.extension.replaced == constructors.map (fun x => ["Basic_classes", x]) &&
        (c.world.inlineAt key).isSome &&
        (c.world.inlineAt ["Num", "{name}Eq"]).isSome &&
        ((publicNames c.exports).unavailableAt missing).isSome && c.world.vacant missing && rejected

example (q : (D : Core.TypeModel) → Standard.Predicates D) : checked .hol q = .ok true := by lem_rfl
example (q : (D : Core.TypeModel) → Standard.Predicates D) : checked .isabelle q = .ok true := by lem_rfl
""")
    subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", proof],
                   check=True, cwd=ROOT)
    print(f"Kernel replay of {name}Eq and {name}Compare passed on both targets.", flush=True)


def check(work, remote, all_comparisons=False):
    src = fetch(work, remote)
    shutil.copy(DATA / "reference_directives.ml", src / "src")
    run("make", "share_directory", cwd=src)
    run("ocamlbuild", "-use-ocamlfind", "-pkg", "yojson", "reference_directives.native",
        cwd=src / "src")
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Directives.Tests",
        "+Silmaril.Logic.Lem.Directives.Linker.Carriers.Tests",
        "+Silmaril.Logic.Lem.Directives.Linker.OrderingTokens.Tests",
        "+Silmaril.Logic.Lem.Directives.Linker.Fallback.Tests",
        "+Silmaril.Logic.Lem.Directives.Linker.Fallback.Standard",
        "+Silmaril.Logic.Lem.Shallow.Standard",
        "+Silmaril.Logic.Lem.Directives.Linker.Output.Tests",
        "+Silmaril.Logic.Lem.Recursion.Source.Hooks",
        "+Silmaril.Logic.Lem.Directives.Linker.Tests", "+Silmaril.Logic.Lem.Library.Adapter.Defs")
    paths = run("git", "ls-files", "*.lem", cwd=src, text=True).splitlines()
    if len(paths) != 75 or not TYPE_ERRORS | REJECTED <= set(paths):
        raise SystemExit("unexpected upstream corpus")
    original = {p: reference(src, p) for p in paths}
    totals, sizes, missing = replay(src, work, original)
    print("Original inputs", dict(totals), flush=True)
    if totals != Counter(nodes=7290, directives=2210, files=58, compared=2203,
                         events=3131, installs=7814):
        raise SystemExit("unexpected original coverage")

    supplement = {}
    for p, text in probes(src):
        variant = work / "probes" / p
        variant.parent.mkdir(parents=True, exist_ok=True)
        variant.write_text(text)
        rows = reference(src, variant)
        # Truncated suffixes must have no effects. Replay checks this too.
        supplement[p] = rows + [[] for _ in range(sizes[p] - len(rows))]
    if set(supplement) != missing:
        raise SystemExit(f"unexpected missing directive snapshots {sorted(missing)}")
    extra, _, _ = replay(src, work, supplement)
    print("Supplementary lookups", dict(extra))
    if extra != Counter(nodes=120, directives=7, files=4, compared=7, events=63, installs=401):
        raise SystemExit("unexpected supplementary coverage")
    events = Counter(e["tag"] for rows in (original | supplement).values() if rows
                     for group in rows for e in group)
    print("Combined effects", dict(sorted(events.items())))
    for name in COMPARISONS if all_comparisons else ["nat"]:
        kernel_comparison(src, work, name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, nargs="?", help="local checkout of the Lem pin")
    parser.add_argument("--all-comparisons", action="store_true",
                        help="kernel-check all eight Num comparison pairs (default: nat only)")
    args = parser.parse_args()
    remote = str(args.repository.resolve()) if args.repository else URL
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), remote, args.all_comparisons)
