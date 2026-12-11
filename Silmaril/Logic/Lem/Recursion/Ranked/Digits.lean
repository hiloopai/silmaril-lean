module

public import Silmaril.Logic.Lem.Recursion.Examples.Catalogue
public import Silmaril.Logic.Lem.Recursion.Ranked.Decimal
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Classes.Adapter.Defs
import all Init.Data.Repr

/-! # Named decimal helpers with full predicate equality

The signatures, bodies and termination requests are from
string_extra.lem (40–47 and 60–67) at
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE.
The local prelude names the scalar methods explicitly. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Digits
open Core Library
open scoped Shallow
set_option maxRecDepth 40000

def natFiles := lem_files% [
  "basic_classes.lem" => "val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool",
  "num.lem" => "open import Basic_classes
class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
val (=) : nat -> nat -> bool
let (=) = unsafe_structural_equality
val natAdd : nat -> nat -> nat
let (+) = natAdd
val natDiv : nat -> nat -> nat
let (/) = natDiv
val natMod : nat -> nat -> nat
let (mod) = natMod",
  "list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a",
  "string_extra.lem" => "open import Num List
val chr : nat -> char
val stringFromNatHelper : nat -> list char -> list char
let rec stringFromNatHelper n acc =
  if n = 0 then
    acc
  else
    stringFromNatHelper (n / 10) (chr (n mod 10 + 48) :: acc)

declare {isabelle} termination_argument stringFromNatHelper = automatic"]

def naturalFiles := lem_files% [
  "basic_classes.lem" => "val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool",
  "num.lem" => "open import Basic_classes
type natural
class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNatural : natural -> nat
val naturalFromNumeral : numeral -> natural
instance (Numeral natural) let fromNumeral n = naturalFromNumeral n end
val (=) : natural -> natural -> bool
let (=) = unsafe_structural_equality
val naturalAdd : natural -> natural -> natural
let (+) = naturalAdd
val naturalDiv : natural -> natural -> natural
let (/) = naturalDiv
val naturalMod : natural -> natural -> natural
let (mod) = naturalMod",
  "list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a",
  "string_extra.lem" => "open import Num List
val chr : nat -> char
val stringFromNaturalHelper : natural -> list char -> list char
let rec stringFromNaturalHelper n acc =
  if n = 0 then
    acc
  else
    stringFromNaturalHelper (n / 10) (chr (natFromNatural (n mod 10 + 48)) :: acc)

declare {isabelle} termination_argument stringFromNaturalHelper = automatic"]

noncomputable section

/-- Division and remainder on either unsigned type have the same
interpretation under both selections. -/
def ops (isa : Bool) : Numbers.Catalogue (Scalar.types .unit) :=
  let names := ["natDiv", "natMod", "naturalDiv", "naturalMod", "natFromNatural"]
  let profile := if isa then Numbers.Profile.isabelle else Lem.Standard.holNumbers
  let unsigned := (Numbers.integral profile .unit).filter (fun e => names.contains e.name)
  ⟨profile.target, [], Strings.chr .unit :: unsigned⟩

def chars : Ty 0 := .list Scalar.char

def nat (isa : Bool) : Option (Nat → List UInt8 → List UInt8) :=
  Recursion.Examples.Catalogue.read (ops isa) natFiles ["String_extra", "stringFromNatHelper"]
    (.arr .nat (.arr chars chars))

theorem nat_eq (isa : Bool) : nat isa = some Strings.digits := by cases isa <;> lem_rfl

def natural (isa : Bool) : Option (Nat → List UInt8 → List UInt8) :=
  Recursion.Examples.Catalogue.read (ops isa) naturalFiles ["String_extra", "stringFromNaturalHelper"]
    (.arr Scalar.natural (.arr chars chars))

theorem natural_eq (isa : Bool) : natural isa = some Strings.digits := by cases isa <;> lem_rfl

end
end Silmaril.Logic.Lem.Recursion.Ranked.Digits
