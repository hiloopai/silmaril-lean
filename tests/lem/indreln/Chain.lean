module

import Silmaril.Logic.Lem.Indreln.Source.Chain.Thms
import Silmaril.Logic.Lem.Standard.Thms
import tests.lem.standard.Logical
meta import Silmaril.Logic.Lem.Indreln.Source.Chain.Thms
meta import Silmaril.Logic.Lem.Standard.Thms
meta import tests.lem.standard.Logical

/-! Compare the installed schemes with the pinned backend environments. -/

open Silmaril.Logic.Lem Elaboration Indreln.Source

private def spelling {n} : Core.Ty n → String
  | .nat => "nat"
  | .list a => "(list " ++ spelling a ++ ")"
  | .arr a b => spelling a ++ " -> " ++ spelling b
  | .named c _ _ => if c.arity == 0 && c.numArity == 0 then String.intercalate "." (c.modulePath ++ [c.name])
      else "<applied>"
  | _ => "<unsupported>"

private def run (t : Surface.Target) (f : Surface.File) (rest : List Surface.File) : Check (List String) :=
  let start := f.decls.findIdx (·.span.start.line == 1476)
  (Chain.check f start 2).bind fun original =>
  let pre := original.before.takeWhile (·.span.start.line ≤ 304)
  let focus := {f with decls := pre ++ original.groups}
  (Chain.check focus pre.length 2).bind fun c =>
  (Standard.linkFiles t (c.file :: rest) (profile := Tests.Standard.mathematical t)).bind fun ⟨p, d⟩ => do
    if on : selected t .all ∧ moduleName focus = some "Caml_typedef" then
      have _ := c.linked p.ownsRelations d (.head _) on.2 on.1
      unless c.relations.map (·.name.val) == ["JdomEB", "JdomE"] && c.clauses.length == 11 do
        reject default "unexpected groups"
      c.clauses.mapM fun r => do
        let key := r.name.val ++ "_witness"
        let some ⟨sig, _⟩ := d.world.lookup ["Caml_typedef", key] | reject r.name.span "missing constructor"
        unless sig.arity == 0 do reject r.name.span "expected monomorphic constructor"
        return key ++ " : " ++ spelling sig.body
    else reject default "wrong selection or input"

public def main (paths : List String) : IO Unit := do
  let ss ← paths.mapM fun (p : String) => do return (p, ← IO.FS.readFile p)
  let base :: rest ← IO.ofExcept (parseSources ss) | throw (IO.userError "missing root")
  unless rest.length == 17 do throw (IO.userError "expected all 17 imports")
  for (flag, t) in [("-hol", Surface.Target.hol), ("-isa", .isabelle)] do
    for row in ← IO.ofExcept (run t base rest) do IO.println (flag ++ " " ++ row)
