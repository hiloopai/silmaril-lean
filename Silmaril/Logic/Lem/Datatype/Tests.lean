module

import Silmaril.Logic.Lem.Datatype.Examples
import Silmaril.Logic.Lem.Indreln.Source.Adapter.Result.Defs
meta import Silmaril.Logic.Lem.Datatype.Examples

/-! # Executable Lem group, specialization and pattern regressions -/

namespace Silmaril.Logic.Lem.Datatype.Tests
open Core

private def result (rows : String) (expected : Option Nat) : Bool :=
  match Examples.run rows with
  | .ok x => x == expected
  | .error _ => false

#guard result "Box (More <| payload = true; next = End |> k End [(n,End)]) -> n | _ -> 0" (some 42)
#guard result "Box (More <| payload = false |> _ _ _) -> 0 | Box (More _ k _ _) -> k" (some 7)
#guard result "Box End -> 0" none
#guard (Examples.run "More _ _ _ _ -> 0").toOption.isNone
#guard (Examples.run "Box (More _ _ _) -> 0").toOption.isNone

private def admitted (s : String) : Option Bool := do
  let file ← (Surface.parseFile s).toOption
  let ds := Source.typeGroups file
  if ds.isEmpty then none else some (Source.elaborateGroups ["Test"] Examples.initial ds).isOk

#guard admitted "type x = C of list x" == some true
#guard admitted "type x = <| f : list x |>" == some true
#guard admitted "type x = A of y and y = B of z and z = | Z" == some true
#guard admitted "type x = A of y and y = B of x" == some false
#guard admitted "type x = <| f : x |>" == some false
#guard admitted "type x = C of (x -> bool) | D" == some false
#guard admitted "type x = C of (bool -> x) | D" == some false
#guard admitted "type neg 'a = 'a -> bool type x = C of neg x | D" == some false
#guard admitted "type x = C of vector x 2 | D" == some false
#guard admitted "type x 'a = C of x (list 'a) | D" == some false
#guard admitted "type x ''n = C of x (''n + 1) | D" == some false
#guard admitted "type x ''n = C of vector ''n bool" == some false
#guard admitted "type x = C of vector bool ''n" == some false
#guard admitted "type x = y and y = x" == some false
#guard admitted "type x = C of y and y = list x" == some true
#guard admitted "type x = C of y and y = x -> bool" == some false
#guard admitted "type t = C of 'a" == some false
#guard admitted "type t = | X and u = | X" == some false
#guard admitted "type t = <| x : bool |> type u = <| x : bool |>" == some false

-- The first member obtains a seed only in the last round. Closing the
-- chain instead leaves every member without a finite witness.
private def chain (last : String) : String :=
  let links := (List.range 31).map fun i => s!"t{i} = | C{i} of t{i+1}"
  "type " ++ String.intercalate " and " links ++ " and t31 = | " ++ last

#guard admitted (chain "Done") == some true
#guard admitted (chain "Back of t0") == some false

/-- The alias changes the width while preserving the argument, and widths
remain part of the result's nominal identity. -/
private def specialized : Bool := (do
  let file ← (Surface.parseFile Examples.declarations).toOption
  let gs ← (Source.elaborateGroups ["Demo"] Examples.initial (Source.typeGroups file)).toOption
  let chunk ← gs.entry? (F := Data.fragment) .ctor [4] ["Demo","Chunk"]
  let vector : Ty 1 := .named Numeric.vectorHead (fun _ => 5) Ty.param
  let term : Ty 1 := .named ⟨["Demo"], "term", 1, 1⟩ (fun _ => 4) Ty.param
  let other ← gs.entry? (F := Data.fragment) .ctor [3] ["Demo","Chunk"]
  return decide (chunk.1 = ⟨1, .arr vector term⟩ ∧ chunk.1 ≠ other.1) &&
    (gs.entry? (F := Data.fragment) .ctor [] ["Demo","Chunk"]).isNone
  : Option Bool).getD false

#guard specialized

private abbrev unary : Source.Profile := ⟨[.ty], ["a"], []⟩

private def maybeAt (ps : List String) (i : Fin ps.length) : Ty ps.length :=
  let p : Source.Profile := ⟨ps.map fun _ => .ty, ps, []⟩
  let args : List (Source.Arg p) := [.ty (.param i)]
  (Source.Arg.expand (unary.nominal ["Maybe"] "maybe") args ⟨rfl, rfl, rfl⟩).erase Fin.elim0

-- Constructor and pattern schemes use this same vector without a transport.
example (ps : List String) (i : Fin ps.length) :
    maybeAt ps i = .named (unary.head ["Maybe"] "maybe") Adapter.anchor (fun _ => .param i) := rfl

-- THE and Map.lookup return the nominal option in the external
-- signatures. The latter specializes the second of two parameters.
example (ps : List String) (i : Fin ps.length) :
    maybeAt ps i = Indreln.Source.Adapter.maybeTy (.param i) := rfl

example {n} (k v : Ty n) :
    (maybeAt ["k", "v"] 1).subst (Core.args₂ k v) = Indreln.Source.Adapter.maybeTy v := rfl

-- The result cast for `fromMaybe d = maybe d id` must reduce when
-- specialization identifies the two formal parameters of `maybe`.
example (i : Fin 2) (σ : Fin 2 → Fin 1) :
    (maybeAt ["a", "b"] i).subst (fun j => .param (σ j)) = maybeAt ["a"] (σ i) := rfl

private abbrev nullary : Source.Profile := ⟨[], [], []⟩

private def ordering (ps : List String) : Ty ps.length :=
  let p : Source.Profile := ⟨ps.map fun _ => .ty, ps, []⟩
  (Source.Arg.expand (nullary.nominal ["Basic_classes"] "ordering")
    ([] : List (Source.Arg p)) ⟨rfl, rfl, rfl⟩).erase Fin.elim0

-- The result of a comparison is independent of the payload parameters.
example (ps qs : List String) (σ : Fin ps.length → Ty qs.length) :
    (ordering ps).subst σ = ordering qs := rfl

private abbrev binary : Source.Profile := ⟨[.ty, .ty], ["a", "b"], []⟩

private def eitherAt (ps : List String) (x y : Fin ps.length) : Ty ps.length :=
  let p : Source.Profile := ⟨ps.map fun _ => .ty, ps, []⟩
  let args : List (Source.Arg p) := [.ty (.param x), .ty (.param y)]
  (Source.Arg.expand (binary.nominal ["Either"] "either") args ⟨rfl, rfl, rfl⟩).erase Fin.elim0

-- Either's instance is used in a larger parameter context and the
-- selector can permute the two parameters. Compare the whole vectors.
example {n : Nat} (σ : Fin 3 → Ty n) :
    (eitherAt ["a", "b", "c"] 2 0).subst σ =
      .named (binary.head ["Either"] "either") Adapter.anchor (Core.args₂ (σ 2) (σ 0)) := rfl

end Silmaril.Logic.Lem.Datatype.Tests
