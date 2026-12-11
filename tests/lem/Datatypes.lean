module

import Silmaril.Logic.Lem.Datatype.Examples
meta import Silmaril.Logic.Lem.Datatype.Examples

/-! Replay only the top-level type groups of the supplied upstream sources. -/

open Silmaril.Logic.Lem Silmaril.Logic.Lem.Datatype
open Silmaril.Logic.Lem.Core (TypeModel TyEnv)

private def env := ((Examples.initial.external ["Pervasives"] "string" ⟨[], [], []⟩).external
  ["Pervasives"] "integer" ⟨[], [], []⟩)

@[instance_reducible] private def types : TypeModel :=
  (Examples.types.bind ⟨["Pervasives"],"string",0,0⟩ fun _ _ => ⟨String, ""⟩).bind
    ⟨["Pervasives"],"integer",0,0⟩ fun _ _ => ⟨Int, 0⟩

/-- Exercise every constructor (including record introduction) in the final carrier table. -/
private def exercise {H : Header} {G : Group H} {I : TypeModel} (h : G.Realizes I) :
    Except String Nat := do
  let ν : Sizes H.lengths := fun _ => 4
  let δ : TyEnv H.params := fun _ => ⟨Bool, false⟩
  let mut total := 0
  for i in List.finRange H.names.length do
    for c in List.finRange (G.body i).count do
      let xs := fun j => ((G.args ν i c j).denote δ).point
      let x := Core.Curried.uncurry δ _ _ (h.model _ (.op ν i c .ctor) δ) xs
      unless (show Bool from h.model _ (.op ν i c .test) δ x) do throw s!"wrong tag for {H.names.get i}"
      total := total + 1
  return total

private def check {path : Elaboration.Key} {E : Source.Env} {dss : Source.Decls} {I : TypeModel}
    (gs : Source.Groups path E dss) (h : gs.Realizes I) : Except String Nat :=
  match gs, h with
  | .nil, _ => .ok 0
  | .cons _ rest, e => do return (← exercise e.1) + (← check rest e.2)

private def parse (path : String) : IO Source.Decls := do
  let file ← IO.ofExcept (Surface.parseFileNamed path (← IO.FS.readFile path))
  let ds := Source.typeGroups file
  if ds.isEmpty then throw (IO.userError s!"no type declarations in {path}")
  return ds

private def accepted (ds : Source.Decls) (path : Elaboration.Key := ["Test"])
    (E : Source.Env := env) (I : TypeModel := types) : IO Unit := do
  let gs ← IO.ofExcept (Source.elaborateGroups path E ds)
  let count ← IO.ofExcept (check gs (gs.realizes I))
  IO.println s!"{ds.length} {ds.flatten.length} {count}"

/-- Check the PPC machine type groups, including the 29 live fields of
`instruction_instance`. Supply the external library type profiles only. -/
private def ppc (root : String) : IO Unit := do
  let dir := root ++ "/examples/ppcmem-model/"
  let mut E := Source.Env.initial
  for (m, x) in [(["Num"], "int32"), ([], "string"), (["Basic_classes"], "ordering")] do
    E := E.external m x ⟨[], [], []⟩
  for (m, x) in [([], "set"), (["Maybe"], "maybe")] do
    E := E.external m x ⟨[.ty], ["a"], []⟩
  E := E.external ["Map"] "map" ⟨[.ty, .ty], ["k", "v"], []⟩
  let relation ← parse (root ++ "/library/relation.lem")
  E := (← IO.ofExcept (Source.elaborateGroups ["Relation"] E relation)).env
  let rec files (E : Source.Env) (I : TypeModel) : List String → IO Unit
    | [] => do accepted (← parse (dir ++ "machineDefTypes.lem")) ["MachineDefTypes"] E I
    | name :: rest => do
      let ds ← parse (dir ++ name ++ ".lem")
      let gs ← IO.ofExcept (Source.elaborateGroups [name.capitalize] E ds)
      files gs.env (gs.install I) rest
  files E .unit ["bitwiseCompatibility", "machineDefUtils", "machineDefFreshIds", "machineDefValue"]

private def rejected (ds : Source.Decls) (site : Option Surface.Name := none) : IO Unit := do
  let .error diag := Source.elaborateGroups ["Test"] env ds
    | throw (IO.userError "unexpectedly accepted a negative case")
  if let some x := site then
    unless diag.span == x.span do throw (IO.userError s!"expected a diagnostic at {x.val}, got {diag}")
  IO.println diag.message

-- Exercise the original section and retain the span check for an
-- unsupported expression at exactly the same source location.
private def restriction (d : Surface.TypeDef) (good bad : String) : IO Unit := do
  let some (key, re) := d.nameSection | throw (IO.userError "missing name section")
  let some r := NameRestriction.rule? re | throw (IO.userError "unsupported fixture")
  unless decide (r.Admits good ∧ ¬r.Admits bad) do
    throw (IO.userError s!"wrong variable-name restriction for {d.name.val}")
  let .ok _ := Source.elaborateGroups ["Test"] env [[{d with nameSection := some (key, "[a-c]")}]]
    | throw (IO.userError "rejected a supported character class")
  rejected [[{d with nameSection := some (key, "[a-c][0-9]")}]] (some d.name)

public def main (args : List String) : IO Unit := do
  let root :: errors := args | throw (IO.userError "missing Lem source tree")
  accepted (← parse (root ++ "/tests/backends/types.lem"))
  let basic ← parse (root ++ "/tests/ident_backend/basic_type.lem")
  let [[t5], [t6]] := basic.drop 4 | throw (IO.userError "unexpected basic_type fixture")
  accepted basic
  for file in ["tests/ident_backend/basic_typedefs.lem", "examples/ocaml_light/caml_typedef.lem"] do
    accepted (← parse (root ++ "/" ++ file))
  let maybe ← parse (root ++ "/library/maybe.lem")
  accepted (maybe ++ (← parse (root ++ "/library/word.lem")))
  let coq ← parse (root ++ "/tests/backends/coq_test.lem")
  let [irregular, empty] := coq.drop 14 | throw (IO.userError "unexpected Coq fixture")
  accepted (coq.take 14)
  ppc root
  restriction t5 "nv" "v"
  restriction t6 "data_ty" "_ty"
  rejected [irregular]
  rejected [empty]
  for file in errors do rejected (← parse file)
