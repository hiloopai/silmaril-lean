module

import Silmaril.Logic.Lem.Indreln.Source.Check
import Silmaril.Logic.Lem.Indreln.Generation.Predicate.Thms
import Silmaril.Logic.Lem.Surface.Defs
meta import Silmaril.Logic.Lem.Indreln.Source.Check
meta import Silmaril.Logic.Lem.Indreln.Generation.Predicate.Thms
meta import Silmaril.Logic.Lem.Surface.Defs

/-! # Source, checker and generated function regressions -/

namespace Silmaril.Logic.Lem.Indreln.Source.Tests

open Core Generation
open Elaboration (Check reject World Scope)

private def scope : Scope := {path := ["Test"], visible := .mk [] [] []}

private def link (source : String) :
    Check (Σ d, Export {} World.initial scope .hol d) := do
  let f ← Surface.parseFileNamed "test.lem" source
  let [d] := f.decls | reject default "expected one declaration"
  return ⟨d, ← linkDecl {} .initial scope .hol d⟩

private def fails (source reason : String) : Bool :=
  match link source with
  | .error e => e.message.contains reason
  | .ok _ => false

-- The tc declaration in tests/ident_backend/basic_defs.lem, covered by NOTICES/Lem/LICENSE.
private def tc := "indreln
[tc : forall 'a. ('a -> 'a -> bool) -> 'a -> 'a -> bool]
base : forall x r .
r x x ==> tc r x x
and
trans : forall x r y z .
tc r x y && tc r y z ==> tc r x z"

#guard (link tc).toOption.any fun ⟨_, a⟩ =>
  a.linked.ps == ["a"] && a.linked.block.rules.map (fun r =>
    (r.name, r.locals.arity, (calls r.premise).length)) == [("base", 2, 0), ("trans", 4, 2)]

private def group := "indreln
[R : bool -> bool -> bool witness type W; check chk;
  results : input -> output -> list W; first : input -> output -> option;
  unsafe_pure : input -> output; uniq : input -> output -> unique]
and [S : bool -> bool witness type V; check test;]
entry : forall (b:bool). S b ==> R b b
and other : forall b. true ==> R b true
and start : forall. true ==> S false
and step : forall. R false true ==> S true"

local instance : TypeModel := TypeModel.unit

private def assignment {n : Nat} : TyEnv n := fun _ => ⟨Bool, false⟩

private def asBool {n : Nat} {a : Ty n} (h : a = .bool) (x : Val assignment a) : Bool :=
  show Val assignment (.bool : Ty n) from h ▸ x

private def boolValue {n : Nat} {a : Ty n} (h : a = .bool) (x : Bool) : Val assignment a :=
  h.symm ▸ (show Val assignment (.bool : Ty n) from x)

private def corrupt {n m : Nat} {σ : Signature n m} {B : Block World.initial.frag σ} {i : Fin m} :
    Witness TypeModel.unit assignment B i → Witness TypeModel.unit assignment B i
  | .node k ρ subs =>
    .node k (fun j =>
      if h : (clause B k).locals.types j = .bool then boolValue h (!(asBool h (ρ j))) else ρ j) subs

private def runSource (src name : String) (fuel : Nat) (input : Bool) :
    Except String (List (List Bool × Option Bool)) := do
  let ⟨_, a⟩ ← (link src).mapError toString
  let b := a.linked
  let some ⟨⟨i,j⟩, _⟩ := b.function? name | throw "missing function"
  if hs : ∀ i j, (b.sig i).types j = .bool then
    let mode := b.mode i j
    let some equal := argumentEq b.sig | throw "no argument equality"
    let eqs := equal TypeModel.unit assignment
    let xs : mode.Tuple TypeModel.unit assignment true := fun p _ => boolValue (hs i p) input
    let v ← (b.execute World.initial.model eqs i j fuel xs).mapError reprStr
    return (Mode.observe mode.choice v).map fun a =>
      let zs := (List.finRange (b.sig i).arity).filterMap fun p =>
        if h : mode.input p = false then some (asBool (hs i p) (a.1 p h)) else none
      let invalid := a.2.map fun w =>
        (b.check World.initial.model eqs i w).isSome &&
          (b.check World.initial.model eqs i (corrupt w)).isNone
      (zs, invalid)
  else throw "expected bool arguments"

#guard (link group).toOption.any fun ⟨_, a⟩ =>
  (a.linked.constructor? "entry_witness").isSome && (a.linked.checker? "test").isSome &&
    (a.linked.checker? "results").isNone && (a.linked.function? "chk").isNone

-- Flipping b invalidates entry's child tuple even though the child still
-- checks against the right relation. The other rule has no child.
#guard (runSource group "results" 4 false).toOption == some [([false], some true), ([true], some false)]
#guard (runSource group "results" 4 true).toOption == some [([true], some true), ([true], some false)]
#guard (runSource group "first" 4 false).toOption == some [([false], none)]

private def errorIs {α} (x : Except String α) (e : Failure) : Bool :=
  match x with | .error s => s == reprStr e | .ok _ => false

#guard errorIs (runSource group "results" 1 true) .depth
#guard errorIs (runSource group "unsafe_pure" 4 true) .unsupportedMode
#guard errorIs (runSource group "uniq" 4 true) .unsupportedMode

private def fromChild := "indreln
  [P : bool -> bool -> bool] and [Q : bool -> bool -> bool; f : input -> output -> list]
  p : forall x. x ==> P x true
  and q : forall x y. P x y ==> Q x y"

#guard errorIs (runSource fromChild "f" 1 true) .depth
#guard (runSource fromChild "f" 2 true).toOption == some [([true], none)]
#guard (runSource fromChild "f" 2 false).toOption == some []

private def partialId := "indreln [R : bool -> bool -> bool; f : input -> output;
  g : input -> output -> option] c : forall x. x ==> R x x"
#guard (runSource partialId "f" 1 true).toOption == some [([true], none)]
#guard (runSource partialId "g" 1 false).toOption == some []
#guard errorIs (runSource partialId "f" 1 false) .unsupportedMode
#guard (runSource "indreln [R : bool -> bool; f : output -> list]
  c : forall x. true ==> R x" "f" 5 true).toOption == some [([false], none), ([true], none)]
#guard errorIs (runSource "indreln [R : bool -> bool; f : input -> list]
  c : forall x. R x ==> R x" "f" 5 true) .depth

#guard fails "indreln [R : bool -> bool] c : forall f x. f (R x) ==> R x" "recursive occurrence"
#guard fails "indreln [R : bool -> bool] c : forall x. true ==> R (R x)" "recursive occurrence"
#guard fails "indreln [R : bool -> bool] c : forall x. R ==> R x" "argument count"
#guard fails "indreln [R : bool -> bool] c : forall x. true ==> S x" "not a member"
#guard fails "indreln [R : bool -> bool] c : forall x y. true ==> R x" "ambiguous"
#guard fails "indreln [R : bool -> bool] c : forall (x:nat). true ==> R x" "inconsistent"
#guard fails "indreln [R : bool -> bool] c : forall R. true ==> R true" "shadowing"
#guard fails "indreln [R : bool -> nat] c : forall. true ==> R true" "return bool"
#guard fails "indreln {ocaml} [R : bool] c : forall. true ==> R" "inactive"
#guard fails "indreln [R : bool; check chk;] c : forall. true ==> R" "missing witness"
#guard fails (group.replace "check test;" "") "missing witness"
#guard fails (group.replace "witness type V; check test;" "") "missing witness"
#guard fails (group.replace "chk;" "entry_witness;") "collision"
#guard fails (group.replace "list W" "list V") "declared witness"
#guard fails (group.replace "input -> output -> list" "input -> list") "mode token"

-- Two successive blocks. The second calls the first as an earlier
-- Core guard. The witness has no recursive child for that guard.
private def successive (v : Bool) (generate : Bool) : Except String Bool := do
  let ⟨_, first⟩ ← (link "indreln [P : bool -> bool] pos : forall x. x ==> P x").mapError toString
  let b := first.linked
  let some p := GroundPlan.ordered? b.block | throw "no plan for P"
  let w := b.executableWorld p
  let extra := if generate then " witness type V;" else ""
  let src := s!"indreln [Q : bool{extra}] done : forall. P {v} ==> Q"
  let f ← (Surface.parseFileNamed "test.lem" src).mapError toString
  let [d] := f.decls | throw "expected Q"
  let a ← (linkDecl b.nextEnv w b.nextScope .hol d).mapError (·.message)
  let some plan := GroundPlan.ordered? a.linked.block | throw "no plan for Q"
  let i : Fin a.members.length := ⟨0, a.linked.wf.1⟩
  let xs := fun j => (((a.linked.sig i).types j).denote assignment).point
  return (plan TypeModel.unit w.model).accepts assignment i xs

#guard (successive true false).toOption == some true
#guard (successive false false).toOption == some false
#guard (successive true true).toOption == some true
#guard (successive false true).toOption == some false

end Silmaril.Logic.Lem.Indreln.Source.Tests
