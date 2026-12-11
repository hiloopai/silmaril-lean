module

public import Silmaril.Logic.Lem.Pattern.Character.Defs
public import Silmaril.Logic.Lem.Library.Strings.Pattern.Defs
public import Silmaril.Logic.Lem.Library.Lists.Defs
public import Silmaril.Logic.Lem.Library.Numbers.Sites.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Hooks
public import Silmaril.Logic.Lem.Directives.Linker.Hooks
public import Silmaril.Logic.Lem.Library.Numbers.Decimal.Thms
public import Silmaril.Logic.Lem.Shallow.Notation
public import Silmaril.Logic.Lem.Classes.Adapter.Defs
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs
import all Silmaril.Logic.Lem.Library.Strings.Pattern.Sites
import all Init.Data.String.Defs

/-! # Digit and signed-string equations for imported Num_extra source

The ordinary forms and their dependencies are excerpts from Lem 3802cb0.
The String file opens only List. See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Decimal.Source
open Core Elaboration
open scoped Shallow

abbrev base := FixedTypes.extend .unit
abbrev D := types .unit
open Datatype.Adapter.Coverage (Table)
def emptyTable (A : TypeModel) : Table A := { lookup := fun _ => none }

/-- Use the shared views, without allocating additional user datatypes.
A string constructor must have its actual pattern registration in scope. -/
def bytes : Pattern.Linker.Profile where
  Evidence f := Pattern.Linker.ImportAt f (Scalar.model base) ×
    @Pattern.Includes f.types _ _ f.runtime (@Core.Lists.model f.types)
  observations i := Datatype.Adapter.Coverage.observations
    (Strings.Patterns.table (emptyTable _) i.1.types)
  extend := fun {f} i ns _ r =>
    letI := f.types
    letI := Datatype.Adapter.Coverage.observations (Strings.Patterns.table (emptyTable _) i.1.types)
    let stringHead := Strings.Patterns.headAt i.1 i.2 (emptyTable _) r
    Pattern.Character.extend i.1 { r with
      head? id := match Strings.Patterns.registered? ns id with
        | some ["String", "empty_string"] => some (stringHead false)
        | some ["String", "cons_string"] => some (stringHead true)
        | _ => r.head? id }

def scalar (t : Surface.Target) :=
  Pattern.Linker.attach (Adapter.adapter t base) bytes fun i w hr hd =>
    let lib : Adapter.Imports base w hd := includeThrough (i.includes hr hd) (Adapter.ownBasis t base)
    (⟨hd, lib.scalar⟩, w.listsIncludes hr rfl)

namespace Digits

def files := lem_files% [
  "assert_extra.lem" => "val failwith: forall 'a. string -> 'a",
  "num.lem" => "
class inline ( Numeral 'a )\x20
  val fromNumeral : numeral -> 'a\x20
end
type integer
val integerFromNumeral : numeral -> integer
instance (Numeral integer)
  let fromNumeral n = integerFromNumeral n
end",
  "num_extra.lem" => "open import Num
open import Assert_extra
val integerOfChar : char -> integer

let integerOfChar = function
  | #'0' -> 0
  | #'1' -> 1
  | #'2' -> 2
  | #'3' -> 3
  | #'4' -> 4
  | #'5' -> 5
  | #'6' -> 6
  | #'7' -> 7
  | #'8' -> 8
  | #'9' -> 9
  | _ -> failwith \"integerOfChar: unexpected character\"
end"]

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

def policy := (Classes.Adapter.rules t).union ((Adapter.rules t base).union
  (Pattern.Linker.rulesWith bytes t D) rfl) rfl

def hooks : Hooks (some (policy t)) D :=
  let chars := scalar t
  let full := (Classes.Adapter.adapter t D).combine chars rfl
  let q : (Adapter.rules t base).target = (Pattern.Linker.rulesWith bytes t D).target := rfl
  let h : (Classes.Adapter.rules t).target = ((Adapter.rules t base).union _ q).target := rfl
  (Classes.Adapter.numerals (.left h) ((Component.left q).trans (.right h)) rfl).orElse full.hooks

def imported := files.link (policy t) D (hooks t) (by rcases on with rfl | rfl <;> lem_rfl)

def integerOfChar : UInt8 → Int :=
  ((Shallow.value? (imported t on).development ["Num_extra", "integerOfChar"]
    ⟨0, .arr Scalar.char Scalar.integer⟩).get (by rcases on with rfl | rfl <;> lem_rfl)).apply Fin.elim0

private def hit (k n : Nat) := if decide (k = n) then true else false

private def rows (k : Nat) : Int :=
  if hit k 48 then 0 else if hit k 49 then 1 else if hit k 50 then 2 else if hit k 51 then 3 else
  if hit k 52 then 4 else if hit k 53 then 5 else if hit k 54 then 6 else if hit k 55 then 7 else
  if hit k 56 then 8 else if hit k 57 then 9 else 0

private theorem code (b : UInt8) : integerOfChar t on b = rows b.toNat := by
  rcases on with rfl | rfl <;> lem_rfl

theorem equation (b : UInt8) : integerOfChar t on b = ofChar 0 b := by
  rw [code]
  simp only [rows, show ∀ k n, (hit k n = true) = (k = n) by simp [hit], ofChar, Digit]
  split_ifs <;> omega

end Digits

namespace HOL4

def files := lem_files% [
  "num.lem" => "
type natural
type integer
val integerNegate : integer -> integer
val integerFromNatural : natural -> integer",
  "list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a",
  "string.lem" => "open import List
val toCharList : string -> list char
val toString : list char -> string
val string_case : forall 'a. string -> 'a -> (char -> string -> 'a) -> 'a
let string_case s c_empty c_cons =
  match (toCharList s) with
    | [] -> c_empty
    | c :: cs -> c_cons c (toString cs)
  end
val empty_string : string
let inline empty_string = \"\"
val cons_string : char -> string -> string
let inline cons_string c s = toString (c :: toCharList s)
declare pattern_match exhaustive string = [ empty_string; cons_string ] string_case",
  "num_extra.lem" => "
open import Num
open import String
open import {hol} `ASCIInumbersTheory`
val naturalOfString : string -> natural
declare hol target_rep function naturalOfString = `toNum`
val integerOfString : string -> integer
let {hol} integerOfString s = match s with
  | cons_string #'-' s' -> integerNegate (integerFromNatural (naturalOfString s'))
  | _ -> integerFromNatural (naturalOfString s)
end"]

variable (q r : Int → Int)
def library := catalogue (.hol q r) .unit

def policy :=
  let num := (Sites.adapter (library q r) D).combine (library q r).adapter rfl
  let ls := (Library.Lists.adapter .hol D).combine (Recursion.Source.adapter .hol D) rfl
  let imports := ls.combine (Directives.Linker.adapter .hol D) rfl
  ((scalar .hol).combine num rfl).combine imports rfl

def imported := files.link _ D (policy q r).hooks (by lem_rfl)
/-- An observation of the ordinary signed parser. The primitive
catalogue has no entry for this key. -/
def signedOp : Op D := ⟨"Num_extra", "integerOfString", Scalar.string.arr Scalar.integer, Decimal.hol⟩
def ref := (Shallow.value? (imported q r).development signedOp.key signedOp.scheme).get (by lem_rfl)

theorem signed_key : (ref q r).key = signedOp.key := by lem_rfl

def integerOfString : List UInt8 → Int := (ref q r).apply Fin.elim0

theorem nil : integerOfString q r [] = 0 := by lem_rfl

private def checkByte (b : UInt8) :=
  let first := if decide (b.toNat = 45) then true else false
  if first then true else false

private theorem cons (b : UInt8) (ds : List UInt8) :
    integerOfString q r (b :: ds) =
      if checkByte b then -(toNum ds : Int) else (toNum (b :: ds) : Int) := by lem_rfl

private theorem check_iff (b : UInt8) : (checkByte b = true) ↔ b = 45 := by
  simp [checkByte]
  exact @UInt8.toNat_inj b 45

theorem equation (s : List UInt8) : integerOfString q r s = Decimal.hol s := by
  cases s with
  | nil => rw [nil]; rfl
  | cons b ds => by_cases h : b = 45 <;> simp [cons, check_iff, h, Decimal.hol, signed, magnitude]

theorem signed_realized : signedOp.Realized (imported q r).development.world.frame :=
  (Op.realized_iff (ref q r) (signed_key q r)).mpr (funext (equation q r))

theorem fixed_iff (z : Int) (s : List UInt8) :
    isabelle z s = integerOfString q r s ↔
      ∀ c ∈ magnitude s, Digit c ∨ ((unhex c % 10 : Nat) : Int) = z := by
  rw [equation]
  exact Decimal.fixed_iff z s

theorem malformed : integerOfString q r "f?A1".toUTF8.data.toList = 5001 := by
  rw [equation]; decide +kernel

end HOL4
end Silmaril.Logic.Lem.Library.Numbers.Decimal.Source
