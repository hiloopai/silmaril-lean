module

public import Silmaril.Logic.Lem.Recursion.Ranked.Digits
public import Silmaril.Logic.Lem.Library.Numbers.Thms
public import Silmaril.Logic.Lem.Library.Strings.Source.Thms
public import Silmaril.Logic.Lem.Library.Strings.Signed.Thms
import all Silmaril.Logic.Lem.Recursion.Ranked.Digits
import all Silmaril.Logic.Lem.Library.Strings.Source.Defs
import all Silmaril.Logic.Lem.Directives.Linker.Declaration

/-! # Live Lem numeric display on the two prover selections

The signatures, bodies and helper termination requests are from
Lem 3802cb0, library/string_extra.lem. The imports combine the
Ranked.Digits method preludes with original append definitions.
See NOTICES/Lem/LICENSE. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.DecimalDisplay
open Core Shallow Recursion.Examples Recursion.Ranked
set_option maxRecDepth 40000

def intFiles := lem_files% [
  "num.lem" => "type int
val intFromNumeral : numeral -> int
instance (Numeral int)
  let fromNumeral n = intFromNumeral n
end
val intLess : int -> int -> bool
let (<) = intLess
val natFromInt : int -> nat",
  "string_extra.lem" => "open import Num List String
val chr : nat -> char
val stringFromNatHelper : nat -> list char -> list char
let rec stringFromNatHelper n acc =
  if n = 0 then
    acc
  else
    stringFromNatHelper (n / 10) (chr (n mod 10 + 48) :: acc)

declare {isabelle} termination_argument stringFromNatHelper = automatic

val stringFromNat : nat -> string
let ~{ocaml;hol} stringFromNat n =\x20
  if n = 0 then \"0\" else toString (stringFromNatHelper n [])

val stringFromInt : int -> string
let ~{ocaml} stringFromInt i =\x20
  if i < 0 then\x20
    \"-\" ^ stringFromNat (natFromInt i)
  else
    stringFromNat (natFromInt i)"]

def integerFiles := lem_files% [
  "num.lem" => "type integer
val integerFromNumeral : numeral -> integer
instance (Numeral integer)
  let fromNumeral n = integerFromNumeral n
end
val integerLess : integer -> integer -> bool
let (<) = integerLess
val naturalFromInteger : integer -> natural",
  "string_extra.lem" => "open import Num List String
val chr : nat -> char
val stringFromNaturalHelper : natural -> list char -> list char
let rec stringFromNaturalHelper n acc =
  if n = 0 then
    acc
  else
    stringFromNaturalHelper (n / 10) (chr (natFromNatural (n mod 10 + 48)) :: acc)

declare {isabelle} termination_argument stringFromNaturalHelper = automatic

val stringFromNatural : natural -> string
let ~{ocaml;hol} stringFromNatural n =\x20
  if n = 0 then \"0\" else toString (stringFromNaturalHelper n [])

val stringFromInteger : integer -> string
let ~{ocaml} stringFromInteger i =\x20
  if i < 0 then\x20
    \"-\" ^ stringFromNatural (naturalFromInteger i)
  else
    stringFromNatural (naturalFromInteger i)"]

/-- Keep the Basic_classes and Num method prelude, then add the signed
methods. Source.files supplies List and the String prefix through (^). -/
def files (big : Bool) : List Surface.File :=
  let pre := if big then Digits.naturalFiles.val else Digits.natFiles.val
  let more := if big then integerFiles.val else intFiles.val
  let add := fun (a b : Surface.File) => { a with decls := a.decls ++ b.decls }
  pre.take 1 ++ ((pre.drop 1).take 1).zipWith add (more.take 1) ++
    (Source.files.val.map fun f => { f with decls := f.decls.take 5 }) ++ more.drop 1

noncomputable section
abbrev D := Scalar.types .unit

def ops (isa : Bool) : Numbers.Catalogue D :=
  let profile := if isa then Numbers.Profile.isabelle else Lem.Standard.holNumbers
  let names := ["natFromInt", "naturalFromInteger"]
  let mag := (Numbers.integral profile .unit).filter (fun e => names.contains e.name)
  let s := (Strings.operations .unit profile).filter (fun e => ["stringFromNat", "stringFromNatural"].contains e.name)
  ⟨profile.target, [], (Digits.ops isa).operations ++ s ++ mag⟩

variable (isa big : Bool)
open Elaboration in
def scalar (t : Surface.Target) :
    Elaboration.Adapter ((Classes.Adapter.rules t).union (Library.Adapter.rules t .unit) rfl) D :=
  fun r i =>
    let c := (Component.left (a := Classes.Adapter.rules t) (b := Library.Adapter.rules t .unit) rfl).trans i
    let s := (Component.right (a := Classes.Adapter.rules t) (b := Library.Adapter.rules t .unit) rfl).trans i
    -- As in Catalogue.hooks the method names are explicit. Only
    -- literals resolve through the original Numeral instances.
    let ch := Classes.Adapter.hooks c
    let methods : Hooks (some r) D := { plan := ch.plan, installKeys := ch.installKeys }
    (Classes.Adapter.numerals c s rfl).orElse
      (methods.orElse (Library.Adapter.adapter t .unit _ s))

/-- Keep the inline append and its alternate spelling active. -/
def policy :=
  let C := ops isa
  let t := C.target
  let n := C.adapter.combine (Catalogue.predicate .unit t) rfl
  let r := (Recursion.Source.adapter t D).combine (Directives.Linker.adapter t D) rfl
  (n.combine r rfl).combine (scalar t) rfl

def linked := success (Elaboration.linkFilesWith _ D (policy isa).hooks (files big))
  (by cases isa <;> cases big <;> lem_rfl)

/-- These equations are specifications for typed observations. -/
def unsignedSpec : Numbers.Op D := if big then fromNatural .unit else fromNat .unit

def signedSpec : Numbers.Op D := if big then
  ⟨"String_extra", "stringFromInteger", Scalar.integer.arr Scalar.string, signedDecimal⟩
  else ⟨"String_extra", "stringFromInt", Scalar.int.arr Scalar.string, signedDecimal⟩

theorem signed_absent : (ops isa).lookup (signedSpec big).key = none := by
  cases isa <;> cases big <;> lem_rfl

theorem unsigned_selection : ((ops isa).lookup (unsignedSpec big).key).isSome = !isa := by
  cases isa <;> cases big <;> lem_rfl

def signed := (value? (linked isa big).val (signedSpec big).key (signedSpec big).scheme).get
  (by cases isa <;> cases big <;> lem_rfl)

def unsigned := (value? (linked isa big).val (unsignedSpec big).key (unsignedSpec big).scheme).get
  (by cases isa <;> cases big <;> lem_rfl)

def signedValue : Bool → Int → List UInt8
  | false => (signed isa false).apply Fin.elim0
  | true => (signed isa true).apply Fin.elim0

def magnitude (δ : TyEnv 0) : Bool → Nat → List UInt8
  | false => (unsigned isa false).apply δ
  | true => (unsigned isa true).apply δ

end
end Silmaril.Logic.Lem.Library.Strings.DecimalDisplay
