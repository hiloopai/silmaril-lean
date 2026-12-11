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

private def names : Namespace :=
  .table ["Maybe"] [("not", ["Bool", "not"]), ("unsafe_structural_equality", Basic.Op.structural.key),
    ("Nothing", ["Maybe", "Nothing"]), ("isJust", ["Maybe", "isJust"]), ("isNothing", ["Maybe", "isNothing"])]
    [] {constructors := [["Maybe", "Nothing"]]}

private def tagSite (ns : Namespace) (rhs : String) : Option String := do
  let src := "declare isabelle target_rep function " ++ rhs
  let file ← (Surface.parseFileNamed "maybe.lem" src).toOption
  let .comparison r ← identify .isabelle {path := ["Maybe"], visible := ns} (← file.decls[0]?).val | none
  return r.name

private def just := "isJust x = not (unsafe_structural_equality x Nothing)"
private def nothing := "isNothing x = (unsafe_structural_equality x Nothing)"

#guard tagSite names just == some "isJust"
#guard tagSite names nothing == some "isNothing"
#guard (tagSite names (nothing.replace "isNothing" "isJust")).isNone
#guard (tagSite names (just.replace "x Nothing" "Nothing x")).isNone
#guard (tagSite names (just.replace "x" "not")).isNone
#guard (tagSite names (nothing.replace "x" "unsafe_structural_equality")).isNone
#guard (tagSite (names.overlay (.mk [] [("not", ["Other", "not"])] [])) just).isNone
#guard (tagSite (names.overlay (.mk [] [("unsafe_structural_equality", ["Other", "eq"])] [])) nothing).isNone
#guard (tagSite (names.overlay (.mk [] [("Nothing", ["Other", "Nothing"])] [])) just).isNone

example : Description.unique (fun x : Bool => x) = some true :=
  (Description.some_iff _ _).2 ⟨rfl, fun _ h => h.symm⟩

example : Description.unique (fun _ : Bool => false) = none :=
  (Description.none_iff _).2 fun ⟨_, h, _⟩ => Bool.false_ne_true h

example : Description.unique (fun _ : Bool => true) = none :=
  (Description.none_iff _).2 fun ⟨_, _, h⟩ => Bool.false_ne_true ((h false rfl).trans (h true rfl).symm)

end Silmaril.Logic.Lem.Library.Structural.Tests
