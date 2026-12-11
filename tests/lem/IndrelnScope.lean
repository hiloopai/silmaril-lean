module

import Silmaril.Logic.Lem.Standard.Carriers
meta import Silmaril.Logic.Lem.Standard.Carriers

/-! # Witness field order in the original OCaml Light input and its imports -/

open Silmaril.Logic.Lem Indreln.Source.Adapter

private abbrev caml := ["Caml_typedef"]
private abbrev ty (x : String) : Core.Ty 0 := named caml x

-- The order is that of the quantified variables, even in EB_pc and EB_tr.
private def expected : List (List (Core.Ty 0)) :=
  [[], [ty "value_name", ty "typescheme"], [ty "constr_name", ty "typeconstr"],
   [.list (ty "typexpr"), ty "constr_name", ty "type_params_opt", ty "typeconstr"],
   [ty "typeconstr_name", .nat], [ty "type_params_opt", ty "typeconstr_name", ty "typexpr"],
   [.list (ty "field_name"), ty "typeconstr_name", .nat],
   [ty "field_name", ty "type_params_opt", ty "typeconstr_name", ty "typexpr"], [.nat, ty "typexpr"]]

private def layout : Layout :=
  ⟨1, ⟨expected.length, fun j =>
    let ts := expected.get j
    ⟨0, ⟨ts.length, ts.get⟩, 0, Fin.elim0⟩⟩, 0⟩

private def check (t : Surface.Target) (fs : List Surface.File) : IO Unit := do
  let ls ← IO.ofExcept <| (Standard.prepare t fs).map Standard.Prepared.layouts
  unless fs.length == 18 && ls.length == 38 do
    throw (IO.userError "expected Caml_typedef and 17 imports with 38 witness heads")
  unless (ls.lookup (nullary caml "JdomEBwitness")).any (fun r => r.layout == layout) do
    throw (IO.userError "wrong JdomEB layout")

public def main (paths : List String) : IO Unit := do
  let ss ← paths.mapM fun (p : String) => do return (p, ← IO.FS.readFile p)
  let fs ← IO.ofExcept <| Elaboration.parseSources ss
  for t in [Surface.Target.hol, .isabelle] do check t fs
  IO.println "Prepared all 18 files on both targets and checked all nine JdomEB constructors."
