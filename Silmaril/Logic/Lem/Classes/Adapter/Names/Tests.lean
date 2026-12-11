module

import Silmaril.Logic.Lem.Classes.Adapter.Names.Thms
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # The type namespace shared by Lem classes, nominals and abbreviations -/

namespace Silmaril.Logic.Lem.Classes.Adapter.Names.Tests
open Elaboration

-- The two type lookups alone would incorrectly keep the nominal.
example (c : Core.TypeCtor) :
    let ns := Namespace.table [] [] [] { types := [("C", c)] }
    let m := Namespace.table [] [] [] { typeReservations := [("C", ["M", "C"])] }
    m.typeAt ["C"] = none ∧ m.typeBindingAt ["C"] = none ∧
      ns.typeAt ["C"] = some c ∧ (ns.overlay m).typeAt ["C"] = none :=
  ⟨rfl, rfl, rfl, rfl⟩

private def base := ("base.lem", "
class (C 'a) val c : 'a -> bool end
")

private def bridge := ("bridge.lem", "include import Base")

private def abbr := ("abbr.lem", "type C = bool")
private def nominal := ("nominal.lem", "type C = Wrap of bool")

private def into := "
open import Bridge
type C = bool
instance (Base.C bool) let c x = x end
val use : C -> bool
let use = c
assert answer : use true
"

private def fromType := "
open import Abbr
class (C 'a) val c : 'a -> bool end
instance (C bool) let c x = x end
val use : Abbr.C -> bool
let use = c
assert answer : use true
"

private def nested := "
import Bridge Nominal
module B = Bridge
module Inner = struct
  open Nominal B
  instance (C bool) let c x = x end
  val use : forall 'a. C 'a => 'a -> bool
  let use x = c x
end
open B Nominal
val make : bool -> C
let make = Wrap
assert answer : Inner.use true
"

private def result (t : Surface.Target) (deps : Sources) (src : String) :=
  (Standard.linkSources t (deps ++ [("client.lem", src)])).map fun b =>
    b.development.claims.map Claim.run

private def rejects (t : Surface.Target) (deps : Sources) (src : String) :=
  (Surface.parseFileNamed "client.lem" src).isOk && !(result t deps src).isOk

-- A type hides the unqualified class in instance heads and in constraints.
-- The defining and reexported qualified names still identify the same class.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  let deps := [base, bridge]
  (result t deps into).toOption == some [true] &&
    (result t deps (into.replace "Base.C" "Bridge.C")).toOption == some [true] &&
    rejects t deps (into.replace "Base.C" "C") &&
    rejects t deps (into ++ "val f : forall 'a. C 'a => 'a -> bool let f x = c x")

-- The local class hides an imported type abbreviation.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  (result t [abbr] fromType).toOption == some [true] &&
    rejects t [abbr] (fromType.replace "Abbr.C" "C")

-- The same modules can be opened in different orders. A nominal
-- needs both its head and its profile restored in the outer scope.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  let deps := [base, bridge, nominal]
  (result t deps nested).toOption == some [true] &&
    rejects t deps (nested.replace "open Nominal B" "open B Nominal") &&
    rejects t deps (nested.replace "open B Nominal" "open Nominal B")

end Silmaril.Logic.Lem.Classes.Adapter.Names.Tests
