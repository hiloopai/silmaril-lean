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


def verify(run, work, src):
    path = src / "src/parser.mly"
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise SystemExit("parser.mly differs from the pin")
    doc = partition(data.decode("ascii"))
    proof = work / "Pinned.lean"
    proof.write_text(f"""module
import Silmaril.Logic.Lem.Surface.Parser.Certificate.Mly.Thms
meta import Lean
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

run_elab do
  for name in [``pinned, ``Records.rule_iff, ``file_rule, ``Records.used, ``Records.checked] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{{name}} depends on an unapproved axiom {{ax}}"
""", encoding="utf-8")
    run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", proof)
    print(f"Numbered grammar and action boundaries verified in the kernel against {len(data)} original bytes")
