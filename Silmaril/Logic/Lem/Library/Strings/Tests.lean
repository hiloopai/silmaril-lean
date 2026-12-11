module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Both selections of Lem 3802cb0, byte boundaries and live bodies

Source excerpts from library/{list,string,string_extra,show}.lem.
See NOTICES/Lem/LICENSE.
-/

namespace Silmaril.Logic.Lem.Library.Strings.Tests
open Elaboration Core

private def strings : Sources := [
  ("list.lem", "val (::) : forall 'a. 'a -> list 'a -> list 'a
val (++) : forall 'a. list 'a -> list 'a -> list 'a
let rec (++) xs ys = match xs with
                     | [] -> ys
                     | x :: xs' -> x :: (xs' ++ ys)
                   end"),
  ("string.lem", "open import List
declare hol      target_rep type char = `char`
declare isabelle target_rep type char = `char`
declare hol      target_rep type string = `string`
declare isabelle target_rep type string = `string`
val toCharList : string -> list char
declare hol      target_rep function toCharList = `EXPLODE`
declare isabelle target_rep function toCharList s = ``s
val toString : list char -> string
declare hol      target_rep function toString = `IMPLODE`
declare isabelle target_rep function toString s = ``s
val (^) [`stringAppend`] : string -> string -> string
let inline stringAppend x y = (toString ((toCharList x) ++ (toCharList y)))
declare hol      target_rep function stringAppend = `STRCAT`
declare isabelle target_rep function stringAppend = infix `@`"),
  ("show.lem", "open import String
open import {hol} `lemTheory`
class (Show 'a)
  val show: 'a -> string
end
instance (Show string)
  let show s = \"\\\"\" ^ s ^ \"\\\"\"
end
val stringFromPair : forall 'a 'b. ('a -> string) -> ('b -> string) -> ('a * 'b) -> string
let stringFromPair showX showY (x,y) =
  \"(\" ^ showX x ^ \", \" ^ showY y ^ \")\"

instance forall 'a 'b. Show 'a, Show 'b => (Show ('a * 'b))
  let show = stringFromPair show show
end

instance (Show bool)
  let show b = if b then \"true\" else \"false\"
end"),
  ("string_extra.lem", "open import {hol} `stringLib`
open import {hol} `ASCIInumbersTheory`
val ord : char -> nat
declare hol target_rep function ord = `ORD`
declare isabelle target_rep function ord = `of_char`
val chr : nat -> char
declare hol target_rep function chr = `CHR`
declare isabelle target_rep function chr = `(%n. char_of (n::nat))`")]

private def read {t ss} (d : Standard.Linked t ss) (x : String) (a : Ty 0) :
    Check (@Val 0 (Scalar.types d.prepared.types) Fin.elim0 a) := do
  let u ← d.development.exported ⟨⟨default, "Probe"⟩, [⟨default, x⟩]⟩ a
  let h := d.development.files.extension.types_eq.trans d.prepared.scalars.eq_types.symm
  return @Term.value _ (Scalar.types d.prepared.types) _ _ (d.development.world.runtimeAt h) u.term Fin.elim0

private def probe (t : Surface.Target) : Check Bool :=
  (Standard.linkSources t strings).bind fun s =>
  (Standard.linkAfter s [("probe.lem", "open import String String_extra Show
let pair = show (\"abc\", false)
let flipped = show (true, \"abc\")
let bytes = show (toString [#'\\xFF'; #'\\x22'; #'\\x00'])
val checkCode : nat -> nat
let checkCode n = ord (chr n)")]).bind fun d => do
  -- The two unannotated bindings must infer different orders of the Show
  -- dictionaries. Adding a val to either client would skip this check.
  let pair : List UInt8 ← read d "pair" Scalar.string
  let flipped : List UInt8 ← read d "flipped" Scalar.string
  let bytes : List UInt8 ← read d "bytes" Scalar.string
  let test : Nat → Nat ← read d "checkCode" (.arr .nat .nat)
  return pair == "(\"abc\", false)".toUTF8.data.toList &&
    flipped == "(true, \"abc\")".toUTF8.data.toList &&
    bytes == [34, 255, 34, 0, 34] && test 255 == 255 && test 257 == 1 &&
    s.foreignSites.length == (if t == .hol then 10 else 7)

#guard [Surface.Target.hol, .isabelle].all fun t => (probe t).toOption == some true

-- A live Isabelle source body wins, even one deliberately unlike the HOL4 operation.
private def decimalProbe (t : Surface.Target) : Check (List UInt8) :=
  (Standard.linkSources t [
    ("string_extra.lem", "val stringFromNat : nat -> string
let ~{ocaml;hol} stringFromNat n = \"!\"
declare hol target_rep function stringFromNat = `num_to_dec_string`"),
    ("probe.lem", "include import String_extra")]).bind fun d => do
  let f : Nat → List UInt8 ← read d "stringFromNat" (.arr .nat Scalar.string)
  return f 10021

#guard (decimalProbe .hol).toOption == some [49, 48, 48, 50, 49]
#guard (decimalProbe .isabelle).toOption == some [33]

private def rejects (t : Surface.Target) (name text : String) :=
  (Surface.parseFileNamed name text).isOk && !(Standard.linkSources t [(name, text)]).isOk

#guard rejects .hol "string.lem" "declare hol target_rep type char = `string`"
#guard rejects .hol "string.lem" "val toString : list char -> string
  declare hol target_rep function toString = `EXPLODE`"
#guard rejects .hol "string_extra.lem" "val chr : nat -> string"
#guard rejects .isabelle "string_extra.lem" "val chr : nat -> char
  declare isabelle target_rep function chr = `CHR`"
#guard rejects .hol "string_extra.lem" "val nth : string -> nat -> char
  let nth s n = #'a' declare hol target_rep function nth l n = `SUB` (n,l)"
#guard rejects .isabelle "string_extra.lem" "val stringFromNat : nat -> string"
#guard rejects .hol "other.lem" "val ord : char -> nat"

end Silmaril.Logic.Lem.Library.Strings.Tests
