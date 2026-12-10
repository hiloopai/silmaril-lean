module

import Silmaril.Logic.Lem.Library.Structural.Thms
import Silmaril.Logic.Lem.Datatype.Adapter.Patterns
meta import Silmaril.Logic.Lem.Library.Structural.Adapter
meta import Silmaril.Logic.Lem.Datatype.Adapter.Patterns

/-! # Application of the structural component with the common datatype and pattern hooks -/

namespace Silmaril.Logic.Lem.Library.Structural.Tests
open Core Elaboration

private def run (t : Surface.Target) (ss : Sources) : Check (List Bool) := do
  let fs ← parseSources ss
  (Datatype.Adapter.prepare t .unit fs).bind fun p =>
    let hooks := ((adapter t p).combine (p.withPatterns t) rfl).hooks
    (linkFilesWith _ _ hooks fs).map fun b => b.claims.map Claim.run

private def maybe := "type maybe 'a = Nothing | Just of 'a
declare hol target_rep type maybe 'a = `option` 'a
declare isabelle target_rep type maybe 'a = `option` 'a
declare hol target_rep function Nothing = `NONE`
declare isabelle target_rep function Just = `Some`

val maybe : forall 'a 'b. 'b -> ('a -> 'b) -> maybe 'a -> 'b
let maybe d f mb = match mb with
  | Just a -> f a
  | Nothing -> d
end
declare isabelle target_rep function maybe = `case_option`
declare hol target_rep function maybe d f mb = `option_CASE` mb d f"

private def either := "type either 'a 'b = Left of 'a | Right of 'b
declare hol target_rep type either = `sum`
declare isabelle target_rep type either = `sum`
val either : forall 'a 'b 'c. ('a -> 'c) -> ('b -> 'c) -> either 'a 'b -> 'c
let either fa fb x = match x with
  | Left a -> fa a
  | Right b -> fb b
end
declare isabelle target_rep function either = `case_sum`
declare hol target_rep function either fa fb x = `sum_CASE` x fa fb"

private def client := "import Maybe Either
let no (x : bool) = false
let yes (x : bool) = true
assert some : Maybe.maybe false yes (Maybe.Just false)
assert none : Maybe.maybe false yes Maybe.Nothing
assert left : Either.either yes no (Either.Left false)
assert right : Either.either yes no (Either.Right false)
assert high : Maybe.maybe no (fun (f : bool -> bool) -> f) (Maybe.Just yes) false"

private def inputs := [("client.lem", client), ("either.lem", either), ("maybe.lem", maybe)]

#guard (run .hol inputs).toOption == some [true, false, true, false, true]
#guard (run .isabelle inputs).toOption == some [true, false, true, false, true]
#guard !(run .hol [("maybe.lem", maybe.replace "mb d f" "d f mb")]).isOk
#guard !(run .hol [("maybe.lem", maybe.replace "Nothing | Just of 'a" "Just of 'a | Nothing")]).isOk
#guard !(run .isabelle [("either.lem", either.replace "Right of 'b" "Right of 'a")]).isOk
#guard !(run .hol [("maybe.lem", maybe), ("client.lem", "let hidden = Maybe.Just true")]).isOk
#guard !(run .hol [("tuple.lem", "let fst (x:bool) = x declare hol target_rep function fst = `FST`")]).isOk
#guard !(run .hol [("lookalike.lem", maybe)]).isOk
#guard !(run .hol [("maybe.lem", maybe ++ "\ndeclare hol target_rep function Nothing = `NONE`")]).isOk

example : Description.unique (fun x : Bool => x) = some true :=
  (Description.some_iff _ _).2 ⟨rfl, fun _ h => h.symm⟩

example : Description.unique (fun _ : Bool => false) = none :=
  (Description.none_iff _).2 fun ⟨_, h, _⟩ => Bool.false_ne_true h

example : Description.unique (fun _ : Bool => true) = none :=
  (Description.none_iff _).2 fun ⟨_, _, h⟩ => Bool.false_ne_true ((h false rfl).trans (h true rfl).symm)

end Silmaril.Logic.Lem.Library.Structural.Tests
