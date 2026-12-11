module

import Silmaril.Logic.Lem.Directives.Inactive.TypeRep.Thms
meta import Silmaril.Logic.Lem.Directives.Inactive.TypeRep.Thms

/-! Exact skipped carrier operands and the single and joint template checks. -/

open Silmaril.Logic.Lem Elaboration CrossTarget Directives.Inactive

private def inspect {ss t} (d : Standard.Linked t ss) : IO Unit := do
  for (k, decl) in declarations d.source.inputs do
    let .directive (.typeRep dst p xs rhs) := decl.val | continue
    if dst == t then continue
    let .ok a := TypeRep.check (.standard d) k decl.span dst p xs rhs
      | throw (IO.userError s!"untyped excluded substitution of {p.root.val}")
    let same := (a.agreement? d.prepared.abstracts (fun _ => 0)).isSome
    let .app name args := rhs.val | throw (IO.userError "expected a Cmm wrapper")
    IO.println s!"{targetName t}\t{decl.span.start.line}\t{p.root.val}\t{name.root.val}\t{args.length}\t{same}"

public def main (paths : List String) : IO Unit := do
  for path in paths do
    let file := (System.FilePath.mk path).fileName.getD ""
    let ss := [(file, ← IO.FS.readFile path)]
    let .ok h := Standard.linkSources .hol ss | throw (IO.userError s!"hol link failed in {file}")
    let .ok i := Standard.linkSources .isabelle ss | throw (IO.userError s!"isabelle link failed in {file}")
    let x := (checkTemplates (.standard h)).isOk
    let y := (checkTemplates (.standard i)).isOk
    let z := (Spine.checkStrict (.standard h) (.standard i)).isOk
    unless x == y && y == z do throw (IO.userError s!"different acceptance of {file}")
    IO.println s!"{file}\t{x}"
    if file == "cmm.lem" then
      unless h.substitutions.length == 3 && i.substitutions.isEmpty do
        throw (IO.userError "different selected substitutions")
      inspect h
      inspect i
