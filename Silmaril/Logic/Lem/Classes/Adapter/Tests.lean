module

import all Init.Data.Repr
import Silmaril.Logic.Lem.Classes.Adapter.Thms
import Silmaril.Logic.Lem.Elaboration.Defs
meta import Silmaril.Logic.Lem.Classes.Adapter.Defs
meta import Silmaril.Logic.Lem.Elaboration.Defs

namespace Silmaril.Logic.Lem.Classes.Adapter.Tests
open Core

-- The shallow file replay exposes Nat.repr for decimal indices and byte lengths.
private def nameReq (path : List String) (i : Fin 2) : Requirement 2 :=
  ⟨⟨path, [("compare", .arr (.param 0) .bool)], false⟩, i⟩

example : dictionaryName (nameReq ["Basic_classes", "Eq"] 0) = "#dictionary:13:Basic_classes2:Eq:0" := by
  decide +kernel
example : dictionaryName (nameReq ["é:", ""] 1) = "#dictionary:3:é:0::1" := by decide +kernel
example : dictionaryName (nameReq ["A.B"] 0) ≠ dictionaryName (nameReq ["A", "B"] 0) := by decide +kernel
example : dictionaryName (nameReq ["Eq"] 0) ≠ dictionaryName (nameReq ["Eq"] 1) := by decide +kernel

private def policy := rules .ocaml
private def hs := (adapter .ocaml TypeModel.unit).hooks

private def values (files : Elaboration.Sources) :=
  (Elaboration.linkSourcesWith policy TypeModel.unit hs files).map fun d =>
    d.development.claims.map Elaboration.Claim.run

private def basic : String × String := ("basic.lem", "
let not b = if b then false else true
let equiv x y = if x then y else not y
class (Eq 'a)
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
instance (Eq bool)
  let (<>) x y = not (equiv x y)
  let (=) = equiv
end
val same [`alsoSame`] : forall 'a. Eq 'a => 'a -> 'a -> bool
let same x y = x = y
let different x y = not (same x y)
assert laws : same false false
")

private def other : String × String := ("other.lem", "
import Basic
module B = Basic
class (Flip 'a) val flip : 'a -> 'a -> bool end
instance (Flip bool)
  let flip = B.isInequal
end
assert old : flip true true
default_instance forall 'a. B.Eq 'a => (Flip 'a)
  let flip = B.isEqual
end
assert newer : flip true true
assert qualified : B.alsoSame false true
assert inferred : B.different false true
assert typed : B.isEqual (true : bool) true
")

#guard (values [other, basic]).toOption == some [true, false, true, false, true, true]

-- Discharging at the alternate name must leave both imported spellings usable.
#guard (values [other, (basic.1, basic.2.replace "let same " "let alsoSame ")]).toOption ==
  some [true, false, true, false, true, true]

private def imported : Bool := Id.run do
  let .ok seed := Elaboration.linkSourcesWith policy TypeModel.unit hs [basic] | return false
  let .ok fs := Elaboration.parseSources [other] | return false
  let .ok b := Elaboration.linkAfter hs seed.development fs | return false
  return b.claims.map Elaboration.Claim.run == [true, false, true, false, true, true]

#guard imported

/-- Two distinct classes have definitionally identical dictionary types.
The reversed prefix must still determine which value goes into each slot. -/
private def twins := ("twins.lem", "
class (Pos 'a) val pos : 'a -> bool end
class (Neg 'a) val neg : 'a -> bool end
instance (Pos bool) let pos x = x end
instance (Neg bool) let neg x = if x then false else true end
val pick : forall 'x. Neg 'x, Pos 'x => 'x -> bool
let pick x = if pos x then neg x else true
assert a : pick true
assert b : pick false
")

#guard (values [twins]).toOption == some [false, true]

/-- An unimported earlier file supplies an instance without opening its names. -/
private def hidden := ("hidden.lem", "open import Basic
instance (Eq bool) let (=) = isInequal let (<>) = isEqual end")

#guard (values [basic, hidden, ("use.lem", "import Basic assert a : Basic.isEqual true true")]).toOption ==
  some [true, false]
#guard (values [basic, hidden, ("use.lem", "import Hidden assert a : Basic.isEqual true true")]).toOption ==
  some [true, false]

/-- Under a union even identical note types occupy different summands.
Only the component that installed the jobs sees their override warning. -/
private def combined : Bool := Id.run do
  let a := adapter .ocaml TypeModel.unit
  let h := (a.combine a rfl).hooks
  let .ok b := Elaboration.linkSourcesWith _ _ h [basic, hidden] | return false
  let .ok fs := Elaboration.parseSources [("use.lem", "import Hidden assert a : Basic.same true true")]
    | return false
  let .ok dev := Elaboration.linkAfter h b.development fs | return false
  let part := Elaboration.Component.left (D := TypeModel.unit) (a := policy) (b := policy) rfl
  let otherPart := Elaboration.Component.right (D := TypeModel.unit) (a := policy) (b := policy) rfl
  let notes := part.readNotes (w := dev.world) dev.files.extension.rules_eq
  let warnings := (overrides notes).map fun (k, p) => (k.dropLast, p.cls.path)
  return dev.claims.map Elaboration.Claim.run == [true, false] &&
    (otherPart.readNotes (w := dev.world) dev.files.extension.rules_eq).isEmpty &&
    warnings == [(["Hidden"], ["Basic", "Eq"])]

#guard combined

private def fails (src : String) : Bool :=
  match Elaboration.parseSources [basic, ("use.lem", src)] with
  | .error _ => false
  | .ok fs => !(Elaboration.linkFilesWith policy TypeModel.unit hs fs).isOk

#guard fails "assert bad : Basic.same true true"
#guard fails "open import Basic assert bad : same [true] [false]"
#guard fails "open import Basic instance (Eq bool) let (=) = equiv end"
#guard fails "open import Basic instance (Eq bool) let (=) = true let (<>) = equiv end"
#guard fails "open import Basic default_instance (Eq bool) let (=) = equiv let (<>) = equiv end"
#guard fails "open import Basic val absent : forall 'a. Eq 'a => 'a -> bool"
#guard fails "open import Basic val bad : forall 'a. 'a -> bool let bad x = x = x"
#guard fails "class (Bad 'a) val m [`n`] : 'a val n : 'a end"

#guard fails "class (C 'a) val foo : 'a -> bool val bar : 'a -> bool end
  instance (C bool) let foo x = x let bar x = foo x end"
#guard fails "class (C 'a) val foo : 'a -> bool end
  instance (C bool) let foo x = x end
  instance (C bool) let foo x = false end"

/-- Method and value annotations refer to their own quantified parameter
names. Even a redundant result annotation must be checked. -/
private def typed := ("typed.lem", "
class (C 'a) val keep : 'a -> 'a end
instance (C bool) let keep (x : bool) : bool = x end
instance forall 'x. (C (list 'x)) let keep xs = (xs : list 'x) end
val echo : forall 'q. C 'q => 'q -> 'q
let echo (x : 'q) : 'q = keep (x : 'q)
assert yes : echo true
assert scoped : let keep = false in keep
let shadow keep = keep
assert local : shadow true
let mono = echo (false : bool)
assert other : mono
")

#guard (values [typed]).toOption == some [true, false, true, false]

#guard fails "class (C 'a) val f : 'a -> bool end instance (C bool) let f (x : nat) = true end"
#guard fails "open import Basic val bad : forall 'a. Eq 'a => 'a -> bool let bad x = (isEqual x x : nat)"
#guard fails "open import Basic val bad : forall 'a. Eq 'a => 'a -> bool let bad (x : 'b) = isEqual x x"

/-- Compare eager installation with the final table without changing
the lexical scope of the original job. -/
private def timing (target : Surface.Target) (src : String) : Option (List Bool × Bool) := do
  let a := adapter target TypeModel.unit
  let .ok b := Elaboration.linkSourcesWith _ _ a.hooks [("example.lem", src)] | none
  let dev := b.development
  let notes := (Elaboration.Component.refl (D := TypeModel.unit) (rules target)).readNotes
    (w := dev.world) dev.files.extension.rules_eq
  let info := inventory notes (Elaboration.publicNames dev.exports)
  let out : Backend.Declaration dev.world.frag ← dev.files.jobs.findSome? fun j => do
    let .install s d _ := j | none
    let (x, _) ← binding d.val
    guard (x.val == "before")
    let result ← (retranslate dev.world info s d).toOption
    return result.val
  if h : out.1.lower = ⟨0, .bool⟩ then
    let t : Body dev.world.frag ⟨0, .bool⟩ := h ▸ out.2
    return (dev.claims.map Elaboration.Claim.run, @Term.value _ dev.world.types _ _ dev.world.runtime t Fin.elim0)
  else none

private def mode := "
class (Mode 'a) val mode [`method`] : 'a -> bool end
instance (Mode bool) let mode x = false end
"

private def methodOverride := mode ++ "
let before = method true
let inline {hol;isabelle} mode x = true
val generic : forall 'a. Mode 'a => 'a -> bool
let generic x = method x
assert early : before
assert late : mode true
assert indirect : generic true
"

private def valueOverride := mode ++ "
val chosen [`pick`] : forall 'a. Mode 'a => 'a -> bool
let chosen x = mode x
let before = pick true
let inline {hol;isabelle} chosen x = true
assert early : before
assert late : pick true
"

private def tableOverride := mode ++ "
class (Pick 'a) val pick : 'a -> bool end
instance (Pick bool) let pick x = true end
let before = pick true
default_instance forall 'a. Mode 'a => (Pick 'a) let pick = mode end
assert early : before
assert late : pick true
"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  timing t methodOverride == some ([false, false, true], false) &&
  timing t valueOverride == some ([false, true], true) &&
  timing t tableOverride == some ([true, false], false)
#guard timing .ocaml methodOverride == some ([false, false, false], false)
#guard fails (mode ++ "let inline {ocaml} mode x = x")
#guard fails (mode ++ "let inline {ocaml} mode x = false let inline {ocaml} method x = true")

end Silmaril.Logic.Lem.Classes.Adapter.Tests
