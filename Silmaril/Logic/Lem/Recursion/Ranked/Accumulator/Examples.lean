module

public import Silmaril.Logic.Lem.Recursion.Examples.Catalogue
public import Silmaril.Logic.Lem.Library.Word.Bodies.Digits
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Classes.Adapter.Defs
import all Init.Data.Repr

/-! # Linked binary digits with a changing accumulator

The unsigned declaration and termination request come from word.lem
(195–201) at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
See NOTICES/Lem/LICENSE. The imports form a small executable prelude.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Examples
open Core Library Word.Bodies
open scoped Shallow
set_option maxRecDepth 60000

def files := lem_files% [
  "num.lem" => "type natural
class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val naturalFromNumeral : numeral -> natural
instance (Numeral natural) let fromNumeral n = naturalFromNumeral n end
val naturalLessEqual : natural -> natural -> bool
val naturalLess : natural -> natural -> bool
let (=) x y = if naturalLess x y then false else naturalLessEqual x y
val naturalGreater : natural -> natural -> bool
let (>) = naturalGreater
val naturalDiv : natural -> natural -> natural
let (/) = naturalDiv
val naturalMod : natural -> natural -> natural
let (mod) = naturalMod",
  "list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a
val reverseAppend : forall 'a. list 'a -> list 'a -> list 'a
let rec reverseAppend xs ys = match xs with | [] -> ys | x::tl -> reverseAppend tl (x::ys) end
val reverse : forall 'a. list 'a -> list 'a
let reverse xs = reverseAppend xs []",
  "word.lem" => "open import Num List
let rec boolListFromNatural acc (remainder : natural) =
 if (remainder > 0) then\x20
   (boolListFromNatural (((remainder mod 2) = 1) :: acc)\x20
      (remainder / 2))
 else
   List.reverse acc\x20
declare termination_argument boolListFromNatural = automatic"]

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

noncomputable section

/-- Keep the scalar carriers fixed for reduction of the annotated
natural argument. Only the numeric imports used by this excerpt are supplied. -/
def ops (isa : Bool) : Numbers.Catalogue (Scalar.types .unit) :=
  let profile := if isa then Numbers.Profile.isabelle else Lem.Standard.holNumbers
  let unsigned := (Numbers.integral profile .unit).filter (fun e => ["naturalDiv", "naturalMod"].contains e.name)
  ⟨profile.target, [], unsigned⟩

def read (isa : Bool) : Option Digits :=
  Recursion.Examples.Catalogue.read (ops isa) files ["Word","boolListFromNatural"] digitsTy

def value (isa : Bool) : Digits := (read isa).get (by cases isa <;> lem_rfl)

end
end Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Examples
