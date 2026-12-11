module

import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Infer
import all Init.Control.State
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Both sides of an inferred match may introduce dictionaries -/

namespace Silmaril.Logic.Lem.Standard.LocalMatch.Qualified.Tests
open Core
open scoped Shallow

private def input := lem_files% ["gate.lem" => "class (Select 'a)
  val pick : 'a -> bool
end
class (Accept 'a)
  val ok : 'a -> bool
end
val fetch : forall 'a. Select 'a => 'a -> bool
let fetch x = pick x
let gate x =
  match fetch x with
  | true -> ok x
  | false -> true
  end"]

private def linked := lem_standard% input .hol
private abbrev predTy : Ty 1 := (.arr (.param 0) .bool)
private abbrev dict := predTy.prod .bool
private def ref := lem_export% linked.development ["Gate", "gate"] ⟨1, dict.arr (dict.arr predTy)⟩

private def gate (A : HOL.Pointed) :
    ((A.carrier → Bool) × Bool) → ((A.carrier → Bool) × Bool) → A.carrier → Bool :=
  lem_at% ref [A]

private def boolGate (A : HOL.Pointed) (x : A.carrier) (a b : Bool) :=
  gate A (fun _ => a, true) (fun _ => b, true) x

private theorem boolGate_eq (A : HOL.Pointed) (x : A.carrier) (a b : Bool) :
    boolGate A x a b = (if b then a else true) := by cases b <;> lem_rfl

-- The dictionaries have identical Core types. Prove the order by
-- evaluation for arbitrary distinct operations, even on the same input.
theorem gate_eq (A : HOL.Pointed) (accept select : (A.carrier → Bool) × Bool) (x : A.carrier) :
    gate A accept select x = (if select.1 x then accept.1 x else true) := by
  rw [← boolGate_eq A x]
  lem_rfl

-- There is no principal carrier for the numeral or the omitted element
-- type of the empty list here. Neither occurrence may default to Bool.
private def hidden := "class (Use 'a)
  val test : 'a -> bool
end
val localUse : forall 'a. Use 'a => bool -> 'a -> bool
let localUse x y = test y
let hide x = localUse x 0"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  !(linkSources t [("hidden.lem", hidden)]).isOk &&
  !(linkSources t [("hidden.lem", hidden.replace "localUse x 0"
    "match localUse x [] with true -> true | false -> false end")]).isOk

-- The formal ok shadows the class method. No Accept instance is available.
private def shadow :=
  (input.val.head?.map (·.source)).getD "" ++ "
let localFetch ok x = match fetch x with true -> ok x | false -> false end
instance (Select bool)
  let pick b = b
end
assert local : localFetch (fun b -> b) true"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  ((linkSources t [("gate.lem",shadow)]).toOption.map fun b =>
    b.development.claims.map (·.run)) == some [true]

-- A nullary row exposes a residual equality dictionary. The payload
-- in the other row shadows the state parameter. An independent
-- function expression fixes the domain of a polymorphic application.
private def files := lem_files% ["lib.lem" => "
type state = <| here : bool |>
type maybe 'a = Nothing | Just of 'a
class (Eq 'a) val (=) : 'a -> 'a -> bool end
instance (Eq bool) let (=) a b = if a then b else if b then false else true end
instance forall 'a. Eq 'a => (Eq (maybe 'a))
  let (=) x y = match x with
    | Nothing -> false
    | Just a -> match y with Nothing -> false | Just b -> a = b end
    end
end
let (&&) a b = if a then b else false
let apply f x = f x
let fold f x y = f x y",
"test.lem" => "open import Lib
let fetch program t prior a inst =
  match prior with
  | Just t -> t.here && (program a = Just inst)
  | Nothing -> (a = t.here) && (program a = Just inst)
  end
let act s m = if s.here then apply (function | Just b -> b | Nothing -> false end) m else false
let step s = fold (fun i (a,b) -> if i.here then a else b) s (true,false)"]

private def client := "open import Lib Test
let off = <| here = false |>
let on = <| here = true |>
let identity x = Just x
assert shadow : fetch identity off (Just on) true true
assert miss : fetch identity off Nothing true true
assert payload : fetch identity on Nothing true false
assert message : act on (Just true)
assert fold_result : step on"

private def maybeTy {n} (a : Ty n) : Ty n :=
  .named ⟨["Lib"], "maybe", 1, 0⟩ Fin.elim0 fun _ => a

private def inspect (t : Surface.Target) : Elaboration.Check Bool :=
  (linkFiles t files.val).map fun ⟨_, b⟩ =>
    let state := fun n => (Library.Scalar.atom ["Lib"] "state" : Ty n)
    let a : Ty 1 := .param 0
    let eq := (a.arr (a.arr .bool)).prod .bool
    let fetch := [eq, Ty.bool.arr (maybeTy a), state 1, maybeTy (state 1), .bool, a]
    let saved := fun name ty =>
      let k := ["Test",name]
      (b.world.bodyAt k).isSome && (Shallow.value? b k ty).isSome
    saved "fetch" ⟨1, fetch.foldr Ty.arr .bool⟩ &&
      saved "act" ⟨0, (state 0).arr ((maybeTy .bool).arr .bool)⟩ &&
      saved "step" ⟨0, (state 0).arr .bool⟩

example : inspect .hol = .ok true ∧ inspect .isabelle = .ok true :=
  ⟨by lem_rfl, by lem_rfl⟩

private def sources {ss} (_ : Shallow.Parsed ss) := ss

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let run := fun a b =>
    let ss := (sources files ++ [("consumer.lem", client)]).map fun (n,s) => (n, s.replace a b)
    (linkSources t ss).toOption.map fun d => d.development.claims.map (·.run)
  run "a = b" "a = b" == some [true,false,false,true,true] &&
    run "a = b" "true" == some [true,false,true,true,true] &&
    run "Just t -> t.here" "Just u -> (if u.here then t.here else false)" == some [false,false,false,true,true] &&
    [("instance (Eq bool) let (=) a b = if a then b else if b then false else true end", ""),
     ("Just t -> t.here", "Just t -> t.absent"), ("Nothing -> false end) m", "Nothing -> b end) m"),
     ("(a,b)", "(a,a)"), ("i.here", "a.here")].all fun (a,b) => (run a b).isNone

end Silmaril.Logic.Lem.Standard.LocalMatch.Qualified.Tests
