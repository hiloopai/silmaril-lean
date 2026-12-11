"""Propose a partition of the original parser.mly independently of ocamlyacc."""

import hashlib
import json
import re

SHA256 = "e1865296519cacf6910af933b391868a15cb49e6a219bd96a188a3f06d8b916e"


def partition(source):
    header, text = source.split("\n%%\n")
    before, after = header.split("\n%start file\n")
    groups = []
    while text.strip():
        head = re.match(r"(\s*)(\w+)(\s*):", text)
        if not head:
            raise SystemExit("unknown parser.mly heading")
        text = text[head.end():]
        alternatives = []
        while m := re.match(r"(\s*)\|(\s*)(\w+(?: \w+)*)?(\s*)\{([^{}]*)\}", text):
            a, b, rhs, gap, action = m.groups()
            fields = [a, b, (rhs or "").split(), gap, action]
            alternatives.append("⟨" + ", ".join(map(json.dumps, fields)) + "⟩")
            text = text[m.end():]
        if not alternatives:
            raise SystemExit(f"missing alternatives for {head[2]}")
        prefix = ", ".join(map(json.dumps, head.groups()))
        groups.append(f"⟨{prefix}, [\n    " + ",\n    ".join(alternatives) + "]⟩")
    rows = ",\n  ".join(groups)
    return f"⟨{json.dumps(before)}, {json.dumps(after)}, [\n  {rows}], {json.dumps(text)}⟩"


def originals(work, src):
    """Prove selection under the actual grammar rows without reading any trace."""
    text = ""
    for i, name in enumerate(["tests/backends/types.lem", "tests/ident_backend/do_notation.lem"]):
        path = src / name
        literal = json.dumps(path.read_bytes().decode("utf-8"), ensure_ascii=False)
        text += f"""
namespace Mixed{i}
lem_file original "{path.name}" => {literal}
theorem selected : Selected (document.rows.map Prod.fst).toArray
    ("{path.name}", include_str "{path.relative_to(work).as_posix()}") original.ast :=
  pinned.selected_iff.mp original.parse
theorem wrongImport : ¬ Selected (document.rows.map Prod.fst).toArray
    ("{path.name}", include_str "{path.relative_to(work).as_posix()}") (dropOpen original.ast) := by
  intro h
  have eq := Except.ok.inj ((pinned.selected_iff.mpr h).symm.trans original.parse)
  exact Bool.false_ne_true (congrArg firstOpen eq)
end Mixed{i}
"""
    return text


def verify(run, work, src):
    path = src / "src/parser.mly"
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise SystemExit("parser.mly differs from the pin")
    doc = partition(data.decode("ascii"))
    proof = work / "Pinned.lean"
    proof.write_text(f"""module
import Silmaril.Logic.Lem.Surface.Parser.Certificate.Mly.Thms
import all Silmaril.Logic.Lem.Shallow.Replay
open scoped Silmaril.Logic.Lem.Shallow
open Silmaril.Logic.Lem.Surface Parser.Certificate Mly
set_option maxRecDepth 50000
set_option Elab.async false

def source := include_str "{path.relative_to(work).as_posix()}"
def document : Document := {doc}

theorem pinned : Records document source where
  first := by decide +kernel
  trailing := by decide +kernel
  groups := by decide +kernel
  exactText := by decide +kernel
  numbered := rfl

example {{i p}} : rule? grammar (i+1) = some p ↔ ∃ body, document.rows[i]? = some (p, body) :=
  pinned.rule_iff
example {{w f}} (h : check w f = true) : ∃ ts : Array Lexer.Token,
    Lexer.ScanSyntax {{file := f.filename}} .adjacent f.source.toList (.ok ts.toList) ∧
    Builds (document.rows.map Prod.fst).toArray ts ["file"] 0 [.decls f.decls] ts.size ∧
    ∀ n, w.Uses n → FileRule n ∧ ∃ p body, document.rows[n-1]? = some (p, body) ∧ Reduction ts n p :=
  pinned.checked h

theorem selected {{name input f}} (h : parseFileNamed name input = .ok f) :
    Selected (document.rows.map Prod.fst).toArray (name,input) f :=
  pinned.selected_iff.mp h

-- Keep source, ranges, paths and all other declarations unchanged.
def firstOpen (f : File) : Bool :=
  f.decls matches ⟨_, .modules .openImport _⟩ :: _
def dropOpen (f : File) : File :=
  match f.decls with
  | ⟨s, .modules .openImport ps⟩ :: ds => {{f with decls := ⟨s, .modules .importOnly ps⟩ :: ds}}
  | _ => f
{originals(work, src)}
run_elab do
  for name in [``pinned, ``Records.rule_iff, ``file_rule, ``Records.used, ``Records.checked,
      ``Records.parsed, ``selected, ``Mixed0.selected, ``Mixed1.selected, ``Mixed0.wrongImport, ``Mixed1.wrongImport] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{{name}} depends on an unapproved axiom {{ax}}"
""", encoding="utf-8")
    run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", proof)
    print(f"Numbered grammar and action boundaries verified in the kernel against {len(data)} original bytes")
    print("Kernel file selection without a trace: types.lem and do_notation.lem")


if __name__ == "__main__":
    from pathlib import Path
    import sys
    import tempfile

    import check

    if len(sys.argv) > 2:
        raise SystemExit("usage: mly.py [local-lem-repo]")
    remote = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else check.URL
    check.run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Surface.Parser.Certificate.Mly.Tests",
              "+Silmaril.Logic.Lem.Shallow.Replay")
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        verify(check.run, work, check.fetch(work, remote))
