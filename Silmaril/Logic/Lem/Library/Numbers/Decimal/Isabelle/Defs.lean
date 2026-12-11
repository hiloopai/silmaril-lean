module

public import Silmaril.Logic.Lem.Library.Numbers.Decimal.Source
public import Silmaril.Logic.Lem.Shallow.Thms
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs
import all Silmaril.Logic.Lem.Library.Strings.Pattern.Sites
import all Init.Data.String.Defs

/-! # The ordinary signed integer parser selected by Isabelle

Declarations from Lem 3802cb0, including the digit function, arithmetic
instances and both List reversal bodies. String opens only List.
See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Decimal.Source.Isabelle
open Core Elaboration
open scoped Shallow

def files := lem_files% [
  "assert_extra.lem" => "val failwith: forall 'a. string -> 'a",
  "num.lem" => "class inline ( Numeral 'a )\x20
  val fromNumeral : numeral -> 'a\x20
end
class ( NumAdd 'a )\x20
  val (+) [`numAdd`] : 'a -> 'a -> 'a
end
class ( NumMult 'a )\x20
  val ( * ) [`numMult`] : 'a -> 'a -> 'a
end
type integer
val integerFromNumeral : numeral -> integer
instance (Numeral integer)
  let fromNumeral n = integerFromNumeral n
end
val integerNegate : integer -> integer
val integerAdd : integer -> integer -> integer
instance (NumAdd integer)
  let (+) = integerAdd
end
val integerMult : integer -> integer -> integer
instance (NumMult integer)
  let ( * ) = integerMult
end",
  "list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a
val reverseAppend : forall 'a. list 'a -> list 'a -> list 'a (* originally named rev_append *)
let rec reverseAppend l1 l2 = match l1 with\x20
                                | [] -> l2
                                | x :: xs -> reverseAppend xs (x :: l2)
                               end
declare termination_argument reverseAppend = automatic
val reverse : forall 'a. list 'a -> list 'a (* originally named rev *)
let reverse l = reverseAppend l []\x20",
  "string.lem" => "open import List
val toCharList : string -> list char",
  "num_extra.lem" => "open import Num
open import String
open import Assert_extra
val integerOfString : string -> integer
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
end

val integerOfStringHelper : list char -> integer

let rec integerOfStringHelper s = match s with
  | d :: ds -> integerOfChar d + (10 * integerOfStringHelper ds)
  | [] -> 0
end

declare {isabelle} termination_argument integerOfStringHelper = automatic

let ~{ocaml;hol} integerOfString s = match String.toCharList s with
  | #'-' :: ds -> integerNegate (integerOfStringHelper (List.reverse ds))
  | ds -> integerOfStringHelper (List.reverse ds)
end"]

local notation "t" => Surface.Target.isabelle
def policy := (Digits.policy t).union (Recursion.Source.policy t) rfl

def hooks : Hooks (some policy) D :=
  let chars := scalar t
  let full := ((Classes.Adapter.adapter t D).combine chars rfl).combine (Recursion.Source.adapter t D) rfl
  let q : (Adapter.rules t base).target = (Pattern.Linker.rulesWith bytes t D).target := rfl
  let h : (Classes.Adapter.rules t).target = ((Adapter.rules t base).union _ q).target := rfl
  let inc : Component (Digits.policy t) policy D := Component.left (a := Digits.policy t) (b := Recursion.Source.policy t) rfl
  let lib := ((Component.left q).trans (.right h)).trans inc
  let numbers := Classes.Adapter.numerals ((Component.left h).trans inc) lib rfl
  numbers.orElse full.hooks

def imported := files.link policy D hooks (by lem_rfl)

theorem linked_ok : Elaboration.linkSourcesWith policy D hooks _ = .ok imported :=
  files.link_ok _

/-- Reference equations for observing the exported source functions.
These entries do not belong to the primitive catalogue. -/
def charOp : Op D := ⟨"Num_extra", "integerOfChar", Scalar.char.arr Scalar.integer, ofChar 0⟩
def helperOp : Op D := ⟨"Num_extra", "integerOfStringHelper", (Ty.list Scalar.char).arr Scalar.integer, helper 0⟩
def signedOp : Op D := ⟨"Num_extra", "integerOfString", Scalar.string.arr Scalar.integer, Decimal.isabelle 0⟩

def charRef := (Shallow.value? imported.development charOp.key charOp.scheme).get (by lem_rfl)
def helperRef := (Shallow.value? imported.development helperOp.key helperOp.scheme).get (by lem_rfl)
def ref := (Shallow.value? imported.development signedOp.key signedOp.scheme).get (by lem_rfl)

theorem char_key : charRef.key = charOp.key := by lem_rfl
theorem helper_key : helperRef.key = helperOp.key := by lem_rfl
theorem signed_key : ref.key = signedOp.key := by lem_rfl

def integerOfChar : UInt8 → Int := charRef.apply Fin.elim0
def integerOfStringHelper : List UInt8 → Int := helperRef.apply Fin.elim0
def integerOfString : List UInt8 → Int := ref.apply Fin.elim0

end Silmaril.Logic.Lem.Library.Numbers.Decimal.Source.Isabelle
