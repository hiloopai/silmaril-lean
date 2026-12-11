module

public import Silmaril.Logic.Lem.Library.Numbers.Powers.Examples
public import Silmaril.Logic.Lem.Library.Basic.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Hooks
public import Silmaril.Logic.Lem.Directives.Linker.Hooks
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Ordinary HOL4 word powers at both widths

Selected declarations of Num and Basic_classes from Lem 3802cb0.
The local prelude binds the natural less-than field directly.
See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Powers.HOL4
open Core Elaboration
open scoped Shallow

def files := lem_files% [
  "basic_classes.lem" => "val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
let inline {hol;isabelle} (=)  = unsafe_structural_equality",
  "num.lem" => "open import Basic_classes
class inline ( Numeral 'a )\x20
  val fromNumeral : numeral -> 'a\x20
end
class ( NumDivision 'a )\x20
  val (/) [`numDivision`] : 'a -> 'a -> 'a
end
class ( NumRemainder 'a )\x20
  val (mod) [`numRemainder`] : 'a -> 'a -> 'a
end
type int32\x20
type int64
val natFromNumeral : numeral -> nat
instance (Numeral nat)
  let fromNumeral n = natFromNumeral n
end
val natLess : nat -> nat -> bool
let (<) = natLess
val natDiv : nat -> nat -> nat
instance ( NumDivision nat )\x20
  let (/) = natDiv
end
val natMod : nat -> nat -> nat
instance ( NumRemainder nat )\x20
  let (mod) = natMod
end
val gen_pow_aux : forall 'a. ('a -> 'a -> 'a) -> 'a -> 'a -> nat -> 'a
let rec gen_pow_aux (mul : 'a -> 'a -> 'a) (a : 'a) (b : 'a) (e : nat) =
   match e with
     | 0 -> a (* cannot happen, call discipline guarentees e >= 1 *)
     | 1 -> mul a b
     | (e' + 2) -> let e'' = e / 2 in
                   let a' = (if (e mod 2) = 0 then a else mul a b) in
                   gen_pow_aux mul a' (mul b b) e''
   end
declare termination_argument gen_pow_aux = automatic
let gen_pow (one : 'a) (mul : 'a -> 'a -> 'a) (b : 'a) (e : nat) : 'a =\x20
  if e < 0 then one else\x20
  if (e = 0) then one else gen_pow_aux mul one b e
val int32FromNumeral : numeral -> int32
instance (Numeral int32)
  let fromNumeral n = int32FromNumeral n
end
val int32Mult : int32 -> int32 -> int32
val int32Pow : int32 -> nat -> int32
let {ocaml;hol} int32Pow = gen_pow 1 int32Mult
declare isabelle target_rep function int32Pow = infix `^`
val int64FromNumeral : numeral -> int64
instance (Numeral int64)
  let fromNumeral n = int64FromNumeral n
end
val int64Mult : int64 -> int64 -> int64
val int64Pow : int64 -> nat -> int64
let {ocaml;hol} int64Pow = gen_pow 1 int64Mult
declare isabelle target_rep function int64Pow = infix `^`"]

abbrev D := types .unit

/-- Equations to observe in the HOL4 development. The right sides
are the functions exported by the independent Isabelle clients. -/
def op32 : Op D := ⟨"Num", "int32Pow", power FixedTypes.int32, Examples.pow32⟩
def op64 : Op D := ⟨"Num", "int64Pow", power FixedTypes.int64, Examples.pow64⟩

noncomputable section

def basicRules : Rules := {Basic.rules .hol with basis := Basis.on (@Indreln.Compile.quantifierModel D)}
def basic : Adapter basicRules D := fun _ i => Basic.hooks (t := .hol) i.rules
  (some (includeThrough i.primitives (Basis.onSelf (@Indreln.Compile.quantifierModel D))))

variable (q r : Int → Int)
def lib := catalogue (.hol q r) .unit
def cls := Classes.Adapter.rules .hol
def sc := Adapter.rules .hol (FixedTypes.extend .unit)
def primitives : Adapter (cls.union sc rfl) D := fun rules i =>
  let c := (Component.left (a := cls) (b := sc) rfl).trans i
  let l := (Component.right (a := cls) (b := sc) rfl).trans i
  (Classes.Adapter.numerals c l rfl).orElse
    ((Library.Adapter.adapter .hol _ rules l).orElse (Classes.Adapter.adapter .hol D 512 rules c))

def policy :=
  let imports := (basic.combine primitives rfl).combine (Directives.Linker.adapter .hol D) rfl
  let num := (lib q r).adapter.combine (Recursion.Source.adapter .hol D) rfl
  imports.combine num rfl

def linked := linkFilesWith _ D (policy q r).hooks files.val

/-- Require both exports to resolve at their original keys and schemes. -/
def exports {p fs} (b : DevelopmentWith p D fs) :
    Option ((BitVec 32 → Nat → BitVec 32) × (BitVec 64 → Nat → BitVec 64)) :=
  match Shallow.value? b op32.key op32.scheme, Shallow.value? b op64.key op64.scheme with
  | some a, some c =>
    if a.key = op32.key ∧ c.key = op64.key then some (a.apply Fin.elim0, c.apply Fin.elim0)
    else none
  | _, _ => none

def read := (linked q r).toOption.bind exports

end
end Silmaril.Logic.Lem.Library.Numbers.Powers.HOL4
