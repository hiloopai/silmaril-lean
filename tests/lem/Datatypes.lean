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

private def check {E : Source.Env} {dss : Source.Decls} {I : TypeModel}
    (gs : Source.Groups ["Test"] E dss) (h : gs.Realizes I) : Except String Nat :=
  match gs, h with
  | .nil, _ => .ok 0
  | .cons _ rest, e => do return (← exercise e.1) + (← check rest e.2)

private def parse (path : String) : IO Source.Decls := do
  let file ← IO.ofExcept (Surface.parseFileNamed path (← IO.FS.readFile path))
  let ds := Source.typeGroups file
  if ds.isEmpty then throw (IO.userError s!"no type declarations in {path}")
  return ds

private def accepted (ds : Source.Decls) : IO Unit := do
  let gs ← IO.ofExcept (Source.elaborateGroups ["Test"] env ds)
  let count ← IO.ofExcept (check gs (gs.realizes types))
  IO.println s!"{ds.length} {ds.flatten.length} {count}"

private def rejected (ds : Source.Decls) : IO Unit := do
  let .error diag := Source.elaborateGroups ["Test"] env ds
    | throw (IO.userError "unexpectedly accepted a negative case")
  IO.println diag.message

public def main (args : List String) : IO Unit := do
  let root :: errors := args | throw (IO.userError "missing Lem source tree")
  for file in ["tests/backends/types.lem", "tests/ident_backend/basic_type.lem",
      "tests/ident_backend/basic_typedefs.lem", "examples/ocaml_light/caml_typedef.lem"] do
    accepted (← parse (root ++ "/" ++ file))
  let maybe ← parse (root ++ "/library/maybe.lem")
  accepted (maybe ++ (← parse (root ++ "/library/word.lem")))
  let coq ← parse (root ++ "/tests/backends/coq_test.lem")
  let [irregular, empty] := coq.drop 14 | throw (IO.userError "unexpected Coq fixture")
  accepted (coq.take 14)
  rejected [irregular]
  rejected [empty]
  for file in errors do rejected (← parse file)
