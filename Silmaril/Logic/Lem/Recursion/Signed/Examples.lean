module

public import Silmaril.Logic.Lem.Recursion.Examples.Catalogue
public import Silmaril.Logic.Lem.Recursion.Signed.Powers
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Classes.Adapter.Defs
import all Init.Data.Repr

/-! # Named signed powers for both selections

The signatures and recursive clauses are from num.lem (1505–1509
and 1686–1690) at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
See NOTICES/Lem/LICENSE. The prelude uses explicit method aliases
and the original numeral and arithmetic interpretations. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Signed.Examples
open Core Library
open scoped Shallow
set_option maxRecDepth 40000

def rationalFiles := lem_files% [
  "basic_classes.lem" => "val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool",
  "num.lem" => "open import Basic_classes
type integer
type rational
class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val integerFromNumeral : numeral -> integer
instance (Numeral integer) let fromNumeral n = integerFromNumeral n end
val rationalFromNumeral : numeral -> rational
instance (Numeral rational) let fromNumeral n = rationalFromNumeral n end
val integerGreater : integer -> integer -> bool
val integerAdd : integer -> integer -> integer
val integerMinus : integer -> integer -> integer
val rationalMult : rational -> rational -> rational
val rationalDiv : rational -> rational -> rational
val (=) : integer -> integer -> bool
let (=) = unsafe_structural_equality
let (>) = integerGreater
let (+) = integerAdd
let (-) = integerMinus
let ( * ) = rationalMult
let (/) = rationalDiv
val rationalPowInteger : rational -> integer -> rational
let rec rationalPowInteger b e =
  if e = 0 then 1 else
  if e > 0 then rationalPowInteger b (e - 1) * b else
  rationalPowInteger b (e + 1) / b"]

def realFiles := lem_files% [
  "basic_classes.lem" => "val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool",
  "num.lem" => "open import Basic_classes
type integer
type real
class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val integerFromNumeral : numeral -> integer
instance (Numeral integer) let fromNumeral n = integerFromNumeral n end
val realFromNumeral : numeral -> real
instance (Numeral real) let fromNumeral n = realFromNumeral n end
val integerGreater : integer -> integer -> bool
val integerAdd : integer -> integer -> integer
val integerMinus : integer -> integer -> integer
val realMult : real -> real -> real
val realDiv : real -> real -> real
val (=) : integer -> integer -> bool
let (=) = unsafe_structural_equality
let (>) = integerGreater
let (+) = integerAdd
let (-) = integerMinus
let ( * ) = realMult
let (/) = realDiv
val realPowInteger : real -> integer -> real
let rec realPowInteger b e =
  if e = 0 then 1 else
  if e > 0 then realPowInteger b (e - 1) * b else
  realPowInteger b (e + 1) / b"]

noncomputable section
open Elaboration Numbers

/-- Fixed carriers let the kernel reduce the closed integer constants. -/
abbrev base := FixedTypes.extend (Rational.extend (Fields.extend .unit))
abbrev D := Scalar.types base

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

def ratOps (isa : Bool) (z : Rat) :=
  if isa then Rational.operations .isabelle () (Fields.extend .unit)
  else Rational.operations Lem.Standard.holNumbers z (Fields.extend .unit)

def ops (isa : Bool) (z : Rat) : Catalogue D :=
  let reals := if isa then Fields.operations .isabelle () .unit
    else Fields.operations Lem.Standard.holNumbers (0 : ℝ) .unit
  let keys := ["rationalDiv", "rationalFromNumeral", "rationalMult", "realDiv", "realFromNumeral", "realMult"]
  ⟨target isa, ["rational", "real"], (ratOps isa z ++ reals).filter (fun e => keys.contains e.name)⟩

def read {ss} (parsed : Shallow.Parsed ss) (isa : Bool) (z : Rat) (key : String) (a : Ty 0) :
    Option (@V D (type a Scalar.integer)) :=
  Recursion.Examples.Catalogue.read (ops isa z) parsed ["Num", key] (type a Scalar.integer)

def rational (isa : Bool) (z : Rat) : Option (Rat → Int → Rat) :=
  read rationalFiles isa z "rationalPowInteger" Rational.ty

theorem rational_hol (z : Rat) : rational false z = some (Powers.rational Lem.Standard.holNumbers z) := by
  rw [← run_rational Lem.Standard.holNumbers z]; lem_rfl

theorem rational_isabelle : rational true 0 = some (Powers.rational .isabelle ()) := by
  rw [← run_rational]; lem_rfl

def real (isa : Bool) : Option (ℝ → Int → ℝ) :=
  read realFiles isa 0 "realPowInteger" Fields.ty

theorem real_eq (isa : Bool) : real isa = some (· ^ ·) := by
  rw [← run_real, ← Nat.cast_one (R := ℝ)]
  cases isa <;> lem_rfl

end
end Silmaril.Logic.Lem.Recursion.Signed.Examples
