module

import Silmaril.Logic.Lem.Directives.Refactoring.Examples
import all Init.Data.String.Modify
meta import Silmaril.Logic.Lem.Directives.Refactoring.Thms
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Lem.Directives.Refactoring
open Elaboration

private def test (x y : String) (t : Surface.Target := .hol) : Check Unit :=
  (check t [("m.lem", x)] [("m.lem", y)]).map fun _ => ()

private def refuses (x y message : String) : Bool :=
  match test x y with
  | .ok _ => false
  | .error err => err.message.startsWith message

-- Exact multiplicity in both directions. A rename must use the Lem selection.
#guard refuses "let f = true" "let f = true let g = true" "published value keys"
#guard refuses "let f = true let g = true" "let f = true" "published value keys"
#guard refuses "let f = true let g = true declare {lem} rename function g = f"
  "let f = true" "published value keys"
#guard refuses "let f = true declare {hol} rename function f = g" "let g = true" "published value keys"
#guard (test "let f = true declare {hol} rename function f = g" "let f = true").isOk
#guard refuses "type t = bool" "type t = bool" "no published values"
#guard refuses "assert p : true" "assert q : true" "claim keys"
#guard refuses "lemma p : true" "assert p : true" "cannot certify claim"
#guard refuses "assert p : true" "assert p : false" "cannot certify claim"
#guard refuses "let f b x = b theorem p : forall x. f true x"
  "let f b x = b theorem p : forall x. f false x" "cannot certify claim"

-- Resolve a nested subject in its original parent. Renaming a function
-- must leave a claim label of the same spelling alone.
private def nested : Linker.Output.History :=
  [(⟨.mod, ["M", "Inner"]⟩, .rename "renamed"),
   (⟨.function, ["M", "Inner", "f"]⟩, .rename "g")]

example : valueName nested ["M", "Inner", "f"] = ["M", "Renamed", "g"] := by rfl
example : claimName nested ["M", "Inner", "f"] = ["M", "Renamed", "f"] := by rfl

-- Grouping can differ even at the same Core type and with the same meaning.
#guard refuses "val f : (bool * bool * bool) -> bool let f x = true"
  "val f : (bool * (bool * bool)) -> bool let f x = true" "cannot certify value"

#guard refuses "open import {hol} `stringTheory` let f = true" "let f = true" "unsupported active backend"

-- The standard linker records this printer. Even identical sites have
-- no independently checked target interpretation in this validator.
#guard
  let ss := [("string.lem", "val stringLength : string -> nat declare hol target_rep function stringLength = `STRLEN`")]
  ((link .hol ss ss).toOption.any fun b => !supported b.before && !(b.validate []).isOk)

-- Inactive foreign syntax cannot justify different published meanings.
#guard refuses "let f = true declare lem target_rep function f = `F`"
  "let f = false" "cannot certify value"

private def chain : Bool := Id.run do
  let base := ("base.lem", "let id a = a")
  let src := [base, ("m.lem", "import Base let twice x = Base.id (Base.id x) assert p : twice true")]
  let .ok b := link .isabelle src src.reverse | return false
  let keys := [["Base", "id"], ["M", "twice"]]
  let some u := b.shared? keys | return false
  let some x := b.before.claim? ["M", "p"] | return false
  let some y := b.after.claim? ["M", "p"] | return false
  return (u.property.claim? x y).isSome && (b.shared? keys.tail).isNone && (b.validate [] keys).isOk

#guard chain

-- Pattern tests and constructors come from different parts of the
-- world. Refute changing even one constructor at an identical scheme.
private def variant (edit : String) : String :=
  "type side 'a = Left of 'a | Right of 'a
   val make : forall 'a. 'a -> side 'a
   let make x = " ++ edit ++ " x
   val left : forall 'a. side 'a -> bool
   let left s = match s with Left _ -> true | Right _ -> false end
   assert concrete : left (make true)
   lemma all : forall x. left (make x)"

private def variantChecks (t : Surface.Target) : Bool := Id.run do
  let ss := [("m.lem", variant "Left")]
  let .ok a := link t ss ss | return false
  let .ok b := link t ss [("m.lem", variant "Right")] | return false
  let k := ["M", "concrete"]
  let some x := b.before.claim? k | return false
  let some y := b.after.claim? k | return false
  return a.constructors.length == 2 && (a.validate []).isOk &&
    x.run && !y.run && !(b.validate []).isOk && (b.claim? k k).isNone

#guard variantChecks .hol
#guard variantChecks .isabelle
#guard !(test "type t = First | Second" "type t = Second | First").isOk

private def sized := "type box ''n 'a = Pack of vector 'a ''n"

private def wrap := sized ++ "
  val wrap : forall 'a. vector 'a 2 -> box 2 'a
  let lem_transform wrap xs = Pack xs
  val emit : forall 'a. vector 'a 2 -> box 2 'a
  let emit xs = wrap xs"

-- Width-specific programs can use the shared intrinsic constructors.
-- Even a batch containing only a sized constructor exports observations.
private def packetChecks (t : Surface.Target) : Bool := Id.run do
  let edited := (wrap.replace "lem_transform" "inline").replace "= wrap xs" "= Pack xs"
  let .ok b := link t [("m.lem", wrap)] [("m.lem", edited)] | return false
  let nested (body : String) := "module Inner = struct " ++ body ++ " end"
  return (test (nested wrap) (nested edited) t).isOk && families b.before == [["M", "Pack"]] &&
    values b.before == [["M", "wrap"], ["M", "emit"]] &&
    (b.validate []).isOk && (test sized sized t).isOk &&
    !(test wrap (edited.replace "2" "3") t).isOk && !(b.matchFamily ["M", "Pack"] ["M", "wrap"]).isOk

-- Both regular members have the same parameter profile.
private def mutualPacket := "module Inner = struct
  type packet ''n = Done | Send of payload ''n
  and payload ''n = Data of vector bool ''n
  end"

#guard (test mutualPacket mutualPacket).isOk
#guard packetChecks .hol
#guard packetChecks .isabelle
#guard refuses (sized ++ " let keep = true") "let keep = true" "numerical family keys"

-- A sized source definition needs its own proof at all sizes. Even
-- identical names and profiles do not count as that proof.
private def size := "val len : forall ''n. ''n >= 1 => nat let len = ''n"
#guard refuses size size "cannot certify numerical family"

run_elab do
  for decl in [``Compared.eval, ``Compared.run, ``Corresponds.holds, ``Relinked.parsed,
      ``check, ``Relinked.Validated.apply, ``Relinked.Validated.entails, ``Relinked.Validated.concrete,
      ``Relinked.Validated.scheme, ``Examples.Rename.validated, ``Examples.Capture.captured,
      ``Examples.SetAlias.validated, ``Examples.SetAlias.incompatible,
      ``Variants.published, ``Variants.symbols?, ``Relinked.represented?, ``Examples.Box.validated,
      ``Families.constructors, ``Families.Agrees.specialize, ``Families.Agrees.profile, ``Relinked.Validated.published,
      ``Examples.Packet.pack, ``Examples.Packet.incompatible] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

end Silmaril.Logic.Lem.Directives.Refactoring
