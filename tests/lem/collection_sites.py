#!/usr/bin/env python3
"""Kernel-check pinned Lem collection primitives and verify linked client inputs."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile

from check import HERE, REV, URL, fetch, run

ROOTS = ("Set_helpers", "Set", "Set_extra", "Map", "Map_extra", "Relation")
OWNERS = ("Basic_classes", "Maybe", *ROOTS)
TARGETS = ("hol", "isabelle")
LEAN = ("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true")


def select(library):
    spans = run(*LEAN, "--run", HERE / "library/Collections.lean", library, text=True)
    sources = {name: (library / f"{name.lower()}.lem").read_bytes() for name in OWNERS}
    sites = {t: {name: [] for name in OWNERS} for t in TARGETS}
    for line in spans.splitlines():
        target, name, kind, start, stop = line.split()
        text = sources[name][int(start):int(stop)].decode()
        if kind == "imports":
            if not text.startswith("open import "):
                raise ValueError(f"unexpected imports in {name}")
            text = "open import " + " ".join(x for x in text.split()[2:] if x in OWNERS)
        sites[target][name].append((kind, text))
    return sites


def slice_sources(sites, root):
    emitted = {}

    def emit(name):
        if name in emitted:
            return
        decls = []
        for kind, text in sites[name]:
            if kind == "imports":
                for dep in text.split()[2:]:
                    emit(dep)
            if name == root or kind in ("imports", "header"):
                decls.append(text)
        emitted[name] = "\n".join(decls)

    emit(root)
    return ",\n".join(
        f'  "{name.lower()}.lem" => {json.dumps(text, ensure_ascii=False)}'
        for name, text in emitted.items()
    )


def client(sources, root, target):
    return f"""module
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Library.Collections.Client.Defs
import Silmaril.Logic.Lem.Library.Collections.Client.Primitives

namespace Silmaril.Logic.Lem.Library.Collections.Replay
open Elaboration
open scoped Shallow

private def files := lem_files% [
{sources}]

private abbrev t := Surface.Target.{target}
private def p := (Shallow.success (Standard.prepare t files.val) (by lem_rfl)).val
private def ops := catalog.filter fun o => o.external t && o.slot.owner == "{root}"
private theorem carriers : Carriers p.types := ⟨p.sets, p.maps⟩
private noncomputable def hooks (i : Client.Primitives.Inputs p.types) :=
  let lib := carriers.mathematical t p.results? (Client.Primitives.imports i)
  let base := over lib p.adapter p.classes (some ⟨p.maps⟩)
  ((Collections.Unavailable.adapter t p.types lib).combine base rfl).hooks

private noncomputable def linked (i : Client.Primitives.Inputs p.types) :=
  files.link _ _ (hooks i) (by lem_rfl)

private def valid {{c reg w fs}} (b : Build c reg w fs) (o : Op) : Bool :=
  let ns := publicNames b.exports
  let k := o.slot.key
  letI := Library.Adapter.sameScheme
  if Collections.Unavailable.eligible c o then
    b.world.vacant k && decide (ns.unavailable k = some o.slot.profile.plain)
  else
    b.files.jobs.any (Client.installs o) &&
    (ns.resolve default k).toOption.map Subtype.val == some k &&
    decide ((b.world.lookup k).map Sigma.fst = some o.profile.lower)

example (i : Client.Primitives.Inputs p.types) : ops.all (valid (linked i).development) := by lem_rfl

end Silmaril.Logic.Lem.Library.Collections.Replay
"""


def check_literal(work, library, subject, parts, client=None):
    # Every line of each declaration is preserved, including inactive alternatives.
    batch = []
    for name, (prefix, ranges) in parts.items():
        lines = (library / name).read_bytes().decode().splitlines()
        text = prefix + "\n".join(
            line for start, end in ranges for line in lines[start - 1:end] if line
        )
        batch.append(f"({json.dumps(name)}, {json.dumps(text, ensure_ascii=False)})")
    if client is not None:
        batch.append(f'("client.lem", {json.dumps(client)})')
    path = work / f"{subject}.lean"
    path.write_text(f"""module
import Silmaril.Logic.Lem.Library.Collections.Client.{subject}

open Silmaril.Logic.Lem
example : Shallow.Parsed [{", ".join(batch)}] := Library.Collections.Client.{subject}.files
""", encoding="utf-8")
    run(*LEAN, path)
    print(f"Verified the pinned source text of Client.{subject}", flush=True)


def replay(work, library):
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Shallow.Standard",
        "+Silmaril.Logic.Lem.Library.Collections.Client.Primitives",
        "+Silmaril.Logic.Lem.Library.Collections.Client.Equality",
        "+Silmaril.Logic.Lem.Library.Collections.Client.Choice",
        "+Silmaril.Logic.Lem.Library.Collections.Client.Image",
        "+Silmaril.Logic.Lem.Library.Collections.Client.Entries",
        "+Silmaril.Logic.Lem.Library.Collections.Client.Extrema",
        "+Silmaril.Logic.Lem.Library.Collections.Client.SetPatterns",
        "+Silmaril.Logic.Lem.Library.Collections.Client.MapEmpty",
        "+Silmaril.Logic.Lem.Library.Collections.Client.MapClaims",
        "+Silmaril.Logic.Lem.Library.Collections.Client.SetClaims",
        "+Silmaril.Logic.Lem.Library.Collections.Client.Arbitrary")
    check_literal(work, library, "MapEmpty", {
        "bool.lem": ("", [(15, 19)]),
        "basic_classes.lem": ("", [(22, 25), (86, 86), (263, 265)]),
        "set.lem": ("open import Basic_classes\n", [(113, 113)]),
        "map.lem": ("open import Bool Basic_classes Set\n",
                    [(14, 14), (44, 46), (56, 56), (181, 181), (214, 215), (225, 225)]),
    })
    check_literal(work, library, "MapClaims", {
        "bool.lem": ("", [(15, 19), (35, 39)]),
        "basic_classes.lem": ("open import Bool\n",
                              [(22, 25), (55, 55), (62, 63), (70, 73), (77, 78),
                               (86, 86), (166, 166), (173, 174), (263, 265), (267, 269)]),
        "num.lem": ("", [(33, 35), (233, 233), (239, 241)]),
        "maybe.lem": ("", [(15, 17)]),
        "map.lem": ("open import Bool Basic_classes Maybe Num\n",
                    [(14, 14), (44, 50), (56, 56), (71, 71), (119, 119), (233, 233),
                     (235, 235), (242, 243), (250, 250), (252, 252)]),
    })
    check_literal(work, library, "SetClaims", {
        "bool.lem": ("", [(15, 19), (35, 39), (105, 110)]),
        "basic_classes.lem": ("", [(86, 86), (166, 166), (173, 174), (263, 265), (267, 269)]),
        "num.lem": ("", [(33, 35), (233, 233), (239, 241)]),
        "set.lem": ("open import Bool Basic_classes\n",
                    [(113, 113), (119, 120), (393, 394), (397, 398), (405, 406), (418, 418), (425, 426)]),
        "set_extra.lem": ("open import Basic_classes Num Set\n", [(68, 76)]),
    })
    check_literal(work, library, "Arbitrary", {
        "set_extra.lem": ("", [(106, 108)]),
    }, "include import Set_extra")
    check_literal(work, library, "SetPatterns", {
        "bool.lem": ("", [(15, 19)]),
        "basic_classes.lem": ("", [(86, 86), (263, 265)]),
        "num.lem": ("", [(33, 35), (233, 233), (239, 241)]),
        "set.lem": ("open import Bool Basic_classes Num\n",
                    [(65, 65), (165, 165), (171, 171), (204, 204), (220, 241)]),
    }, "open import Num\nlet points = ((2 : nat), ((3 : nat), (4 : nat)))")
    check_literal(work, library, "Extrema", {
        "basic_classes.lem": ("", [(22, 25), (86, 86), (263, 265)]),
        "maybe.lem": ("", [(15, 17)]),
        "set.lem": ("open import Basic_classes Maybe\n", [(571, 572), (582, 583), (586, 587), (589, 590)]),
    })
    check_literal(work, library, "Equality", {
        "basic_classes.lem": ("", [(22, 25), (55, 60), (86, 86), (263, 265)]),
        "set.lem": ("open import Basic_classes\n", [(48, 54)]),
        "map.lem": ("open import Basic_classes Set\n", [(14, 14), (26, 32)]),
    })
    check_literal(work, library, "Choice", {
        "bool.lem": ("", [(15, 19), (81, 85)]),
        "basic_classes.lem": ("open import Bool\n", [(22, 25), (55, 55), (62, 63), (70, 73),
                              (77, 78), (86, 86), (166, 166), (173, 174), (263, 265), (267, 269)]),
        "set.lem": ("open import Basic_classes\n", [(65, 65), (72, 73), (77, 80),
                    (113, 113), (119, 120), (150, 151)]),
        "set_extra.lem": ("open import Bool Basic_classes Set\n", [(20, 28)]),
    })
    check_literal(work, library, "Image", {
        "basic_classes.lem": ("", [(55, 55), (77, 77), (86, 86), (166, 166),
                              (173, 174), (263, 265), (267, 269)]),
        "set.lem": ("open import Basic_classes\n", [(316, 316), (318, 319), (393, 393),
                    (397, 398), (412, 412), (513, 514), (521, 522)]),
        "set_extra.lem": ("open import Basic_classes Set\n", [(146, 152), (156, 156)]),
    })
    check_literal(work, library, "Entries", {
        "basic_classes.lem": ("", [(86, 86)]),
        "map.lem": ("open import Basic_classes\n", [(14, 18), (44, 46)]),
        "map_extra.lem": ("open import Basic_classes Map\n", [(64, 69)]),
    })
    sites = select(library)
    for t in TARGETS:
        for root in ROOTS:
            path = work / f"{t}_{root}.lean"
            src = slice_sources(sites[t], root)
            path.write_text(client(src, root, t), encoding="utf-8")
            run(*LEAN, path)
            kinds = [k for k, _ in sites[t][root]]
            print(f"{t} {root} checked {kinds.count('call')} callable and "
                  f"{kinds.count('unavailable')} unavailable specifications", flush=True)
    print(f"Replayed the primitive slices at Lem {REV}")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 tests/lem/collection_sites.py [local-lem-repository]")
    remote = str(Path(sys.argv[1]).resolve()) if len(sys.argv) == 2 else URL
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        try:
            replay(work, fetch(work, remote) / "library")
        except subprocess.CalledProcessError as err:
            if err.stdout:
                print(err.stdout if isinstance(err.stdout, str) else err.stdout.decode(), file=sys.stderr)
            raise
