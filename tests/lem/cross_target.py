#!/usr/bin/env python3
"""Check the paired Lem examples against a single -hol -isa invocation per batch."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check import HERE, REV, ROOT, URL, fetch, run


def check_prefix(directory):
    hol = (directory / "positiveScript.sml").read_text(encoding="utf-8")
    isa = (directory / "Positive.thy").read_text(encoding="utf-8")
    args = r"dict_Positive_B_a\s+dict_Positive_A_a\s+x\s*=\s*\(\s*"
    if not re.search(r"foo:[^)]*\)\s*" + args + r"dict_Positive_A_a\.first_method\s+x", hol):
        raise SystemExit("expected HOL4 to select the A dictionary after B")
    if not re.search(r"pick\s+" + args + r"\(second_method\s+dict_Positive_B_a\)\s+x", isa):
        raise SystemExit("expected Isabelle to select B from the same prefix")


def check_instance_order(directory, names):
    # All four inputs are already in legal dependency order. Inspect
    # the actual emitted answer, including when the winner is hidden.
    win = names.index("left.lem") > names.index("right.lem")
    hol = (directory / "clientScript.sml").read_text(encoding="utf-8")
    isa = (directory / "Client.thy").read_text(encoding="utf-8")
    if not re.search(rf"answer:bool\)\s*=\s*{'T' if win else 'F'}\s*\)", hol):
        raise SystemExit(f"unexpected HOL4 instance at Client.answer in {names}")
    if not re.search(rf"answer\s*=\s*\(\s*{win}\s*\)", isa):
        raise SystemExit(f"unexpected Isabelle instance at Client.answer in {names}")


def check_private_order(directory):
    # Both final environments contain Right. At the original source
    # sites, only preceding registrations are available.
    hol = (directory / "numScript.sml").read_text(encoding="utf-8")
    isa = (directory / "Num.thy").read_text(encoding="utf-8")
    for name, args in (("chosen", r"dict_Base_Flag_a\s+x"), ("other", "x")):
        if not re.search(rf"\({name}:[^)]*\)\s*{args}\s*=\s*F\s*\)", hol):
            raise SystemExit(f"missing final HOL4 value of {name}")
        if not re.search(rf"\b{name}\s+{args}\s*=\s*\(\s*False\s*\)", isa):
            raise SystemExit(f"missing final Isabelle value of {name}")


def check_library(directory, labels):
    for module in ("Bool", "Basic_classes"):
        stem = module.lower()
        expected = [n for m, n in labels if m == module]
        hol = (directory / f"lem_{stem}AuxiliaryScript.sml").read_text(encoding="utf-8")
        isa = (directory / f"Lem_{stem}Auxiliary.thy").read_text(encoding="utf-8")
        if re.findall(r'^val _ = lem_assertion "(\w+)"', hol, re.M) != expected:
            raise SystemExit(f"wrong HOL4 assertion labels for {module}")
        if re.findall(r"^lemma\s+(\w+)\s*:", isa, re.M) != expected:
            raise SystemExit(f"wrong Isabelle assertion labels for {module}")


def replay(work, src):
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.CrossTarget.Tests",
        "+Silmaril.Logic.Lem.CrossTarget.Audits", "+Silmaril.Logic.Lem.CrossTarget.Private.Tests")
    # Reuse the proved interpreter-only predicate supply for Basic_classes.
    logical = (HERE / "library/numbers/Logical.lean").relative_to(ROOT)
    obj = work / logical.with_suffix(".olean")
    obj.parent.mkdir(parents=True)
    lean = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    run(*lean, "-o", obj, logical)
    search = os.pathsep.join(filter(None, [str(work), os.getenv("LEAN_PATH")]))
    cases, labels = json.loads(run(*lean, "--run", HERE / "CrossTarget.lean", src / "library",
                                   env=dict(os.environ, LEAN_PATH=search)))
    failures = 0
    providers = set()
    for i, (ss, diagnostic) in enumerate(cases):
        directory = work / f"case-{i}"
        directory.mkdir()
        for name, text in ss:
            if not re.fullmatch(r"[a-z_]+\.lem", name):
                raise SystemExit(f"unexpected test filename {name!r}")
            (directory / name).write_bytes(text.encode("utf-8"))
        names = [name for name, _ in ss]
        library = names == ["bool.lem", "basic_classes.lem", "function.lem"]
        auxiliary = ["-auxiliary_level", "auto"] if library else []
        ordered = set(names) == {"base.lem", "left.lem", "right.lem", "client.lem"}
        private = set(names) == {"base.lem", "right.lem", "num.lem"}
        priority = ["-no_dep_reorder"] if ordered or private else []
        result = subprocess.run(
            [src / "bin/lem", "-wl", "ign", "-hol", "-isa", *auxiliary, *priority, *names],
            cwd=directory, capture_output=True, text=True, env=dict(os.environ, LEMLIB=str(src / "library")))
        if result.returncode != int(bool(diagnostic)) or diagnostic not in result.stderr:
            raise SystemExit(f"unexpected reference result for case {i}\n{result.stderr}")
        if ss[0][0] == "positive.lem":
            check_prefix(directory)
        if library:
            check_library(directory, labels)
        if ordered:
            check_instance_order(directory, names)
        if private:
            check_private_order(directory)
            providers.add(tuple(names))
        failures += bool(diagnostic)
        if not diagnostic and len(ss) == 1 and ss[0][0] in {"branch.lem", "dispatch.lem", "prereq.lem"}:
            stem = Path(ss[0][0]).stem
            hol = (directory / f"{stem}Script.sml").read_text(encoding="utf-8")
            isa = (directory / f"{stem.capitalize()}.thy").read_text(encoding="utf-8")
            if stem == "prereq":
                # Look at the nonempty branch of the actual flag definition.
                h = r"flag:bool\)\s*=\s*\(\(case\s+\[\(T, T, T\)\].*x :: _ => T\b"
                i_pattern = r"flag\s*=\s*\(\s*\(case\s+\[\(True, \(True, True\)\)\].*x # _ => False\b"
            else:
                h = r"flag:bool\)\s*=\s*T\b"
                i_pattern = r"flag\s*=\s*\(\s*False\b"
            if not re.search(h, hol) or not re.search(i_pattern, isa):
                raise SystemExit(f"expected the two different definitions of {stem}.flag")
    if providers != {("base.lem", "num.lem", "right.lem"), ("base.lem", "right.lem", "num.lem")}:
        raise SystemExit("missing private supplier order")
    print("Checked emitted chosen and other definitions with early and late Right")
    print(f"Lem {REV}: {len(cases) - failures} accepted batches, {failures} expected errors")
    print("Checked both dictionary projections and Client.answer in four instance orders")
    print("Checked both emissions of Branch.flag, Dispatch.flag and Prereq.flag and 22 linked Bool claims per target")
    print("Linked Bool, Basic_classes and Function in both modes: 31 true claims with matching labels, 6 unavailable keys, "
          "28 qualified keys and 4 compared Function bodies")


def kernel_bool(work, src, mathematical=False):
    """Check the joint link, original equations and observations from the original bytes."""
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Library.Boolean.Installation.Thms",
        "+Silmaril.Logic.Lem.Directives.Linker.Whole.Read")
    original = (src / "library/bool.lem").read_bytes().decode("utf-8")
    path = work / "JointBool.lean"
    proof = """module
import Silmaril.Logic.Lem.CrossTarget.Thms
import all Silmaril.Logic.Lem.Library.Boolean.Installation.Thms
import all Silmaril.Logic.Lem.Directives.Linker.Whole.Read
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Lem.CrossTarget
open scoped Shallow
set_option maxRecDepth 65536

private def parsed := lem_files% ["bool.lem" => BOOL_TEXT]
private def sources := (fun {ss} (_ : Shallow.Parsed ss) => ss) parsed
noncomputable section
private def preset : (t : Surface.Target) → Standard.Profile t := PRESET
private def batch (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) :=
  Shallow.success (Standard.linkFiles t parsed.val (profile := preset t))
    (by rcases ok with rfl | rfl <;> lem_rfl)
private def linked (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) : Standard.Linked t sources :=
  ⟨(batch t ok).val.1, parsed.val, parsed.property, (batch t ok).val.2⟩
private def h := linked .hol (.inl rfl)
private def i := linked .isabelle (.inr rfl)
private def pair : Linked sources true :=
  ⟨h, i, (Shallow.success (compare h i true) (by lem_rfl)).val.down⟩
private theorem ok : linkSources sources true (profile := preset) = .ok pair :=
  (linkSources_iff pair (profile := preset)).mpr
    ⟨Standard.linkSources_of_files parsed.property (batch .hol (.inl rfl)).property,
     Standard.linkSources_of_files parsed.property (batch .isabelle (.inr rfl)).property⟩

private def good {t ss} (d : Standard.Linked t ss) : Bool :=
  let xs := observations d
  xs.length == 22 && xs.all Prod.snd

private def complete {t ss} (d : Standard.Linked t ss) : Prop :=
  Library.Boolean.Installation.Complete d.prepared.rules.target (Scheduled.sites d.development.files)

private def directives {t} (p : Standard.Prepared t) : Directives.Linker.Whole.Config t p.rules p.types :=
  {selected := rfl, hooks := p.hooks, classes := some p.classes}

private def aligned {t ss} (d : Standard.Linked t ss) : Prop :=
  let A := (Directives.Linker.Whole.alignment (Directives.Linker.Whole.handlers t) t).union
    (Library.Boolean.Installation.law t)
  ∃ x : Reconstruction.Whole.BatchTree _ d.prepared.rules.target d.source.inputs
    (Reconstruction.eraseBuild d.development), x.Matches A

private theorem holTree : aligned h :=
  ((Directives.Linker.Whole.builtin (directives h.prepared)).union Library.Boolean.Installation.reader).covers
    h.development rfl rfl (by lem_rfl)

private theorem isaTree : aligned i :=
  ((Directives.Linker.Whole.builtin (directives i.prepared)).union Library.Boolean.Installation.reader).covers
    i.development rfl rfl (by lem_rfl)

theorem original : ∃ d, linkSources sources true (profile := preset) = .ok d ∧
    (world d.hol).types = (world d.isa).types ∧ good d.hol ∧ good d.isa ∧
    complete d.hol ∧ complete d.isa ∧ aligned d.hol ∧ aligned d.isa :=
  ⟨pair, ok, ((pair.typesEq? ok).get (by lem_rfl)).down, by lem_rfl, by lem_rfl,
    Library.Boolean.Installation.complete (by lem_rfl), Library.Boolean.Installation.complete (by lem_rfl),
    holTree, isaTree⟩
run_elab do
  for ax in ← Lean.collectAxioms ``original do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unapproved axiom {ax}"

end
end Silmaril.Logic.Lem.CrossTarget
"""
    proof = proof.replace("PRESET", "Standard.mathematical" if mathematical else "fun _ => {}")
    path.write_text(proof.replace("BOOL_TEXT", json.dumps(original, ensure_ascii=False)), encoding="utf-8")
    subprocess.run(["lake", "env", "lean", "-s", "262144", "-DautoImplicit=false",
                    "-DwarningAsError=true", str(path)], cwd=ROOT, check=True)
    print("Kernel checked the original Bool joint link, equal carriers, matching Whole trees, "
          "six installation contracts "
          "and 22 true claims per selection, with an axiom audit")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path, help="optional local Lem repository")
    parser.add_argument("--kernel-bool", action="store_true", help="also certify the entire Bool file in Lean")
    args = parser.parse_args()
    remote = str(args.repository.resolve()) if args.repository else URL
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, remote)
        run("make", "bin/lem", cwd=src)
        replay(work, src)
        if args.kernel_bool:
            kernel_bool(work, src)
