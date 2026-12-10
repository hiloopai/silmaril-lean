module

import Silmaril.Logic.Lem.Library.Numbers.Thms
import Silmaril.Logic.Lem.Classes.Adapter.Defs
meta import Silmaril.Logic.Lem.Classes.Adapter.Defs
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Silmaril.Logic.Lem.Library.Numbers.Defs
meta import Silmaril.Logic.Lem.Shallow.Defs
import Silmaril.Logic.Lem.Directives.Linker.Hooks
meta import Silmaril.Logic.Lem.Directives.Linker.Hooks

/-! # Parsed Lem primitive installations and ordinary consumers -/

namespace Silmaril.Logic.Lem.Library.Numbers.Tests
open Core Elaboration
open scoped Shallow

private def hol := Profile.hol (fun _ => 17) (fun _ => -4)
private abbrev D := types .unit
private def policy (p : Profile) :=
  (rules p .unit).union (Adapter.rules p.target (FixedTypes.extend .unit)) rfl
private def hooks (p : Profile) : Hooks (some (policy p)) D :=
  ((adapter p .unit).combine (Adapter.adapter p.target (FixedTypes.extend .unit)) rfl).hooks

-- Recover the actual parsed job after re-export in a second file.
private def sources := lem_files% ["num.lem" => "val natDiv : nat -> nat -> nat"]
private def client := lem_files% ["use.lem" => "include import Num"]
private def imports := lem_link% sources with (policy .isabelle) D (hooks .isabelle)
private def linked := lem_after% imports client (hooks .isabelle)
private def divOp : Op D := ⟨"Num", "natDiv", binary .nat, Nat.div⟩
private def divRef := lem_export% linked.development ["Use", "natDiv"] divOp.scheme
private def file := sources.val.head (by intro h; cases h)
private def decl := file.decls.head (by intro h; cases h)
private def site := fileScope [] (.start (policy .isabelle) D) file "Num"
private theorem job : Job.install site decl divOp.publication ∈ linked.development.files.jobs :=
  List.mem_cons_self ..

private theorem other : Excludes (Adapter.rules .isabelle (FixedTypes.extend .unit))
    site decl divOp.publication :=
  scalar_excludes (by decide +kernel)

example : divRef.apply Fin.elim0 = Nat.div :=
  Op.shallow_eq divRef (by lem_rfl) (installedIn (e := divOp) linked.development other job rfl).2

private def run (p : Profile) (ss : Sources) :=
  let library := (adapter p .unit).combine (Adapter.adapter p.target (FixedTypes.extend .unit)) rfl
  let full := library.combine (Directives.Linker.adapter p.target D) rfl
  linkSourcesWith ((policy p).union (Directives.Linker.rules p.target) rfl) D full.hooks ss

private def num := ("num.lem", "
type int type integer type natural type int32 type int64
val naturalFromInteger : integer -> natural
val integerFromNatural : natural -> integer
val integerDiv : integer -> integer -> integer
val integerMod : integer -> integer -> integer
val int32FromNat : nat -> int32
val int32Add : int32 -> int32 -> int32
val integerFromInt32 : int32 -> integer
val int64FromNat : nat -> int64
val int64Div : int64 -> int64 -> int64
val int64Less : int64 -> int64 -> bool
val int64Greater : int64 -> int64 -> bool
let inline {isabelle} int64Greater x y = int64Less y x")

private def use := ("use.lem", "
open import Num
let magnitude i = integerFromNatural (naturalFromInteger i)
let wrap a b = integerFromInt32 (int32Add (int32FromNat a) (int32FromNat b))
let quotient x y = int64Div (int64FromNat x) (int64FromNat y)
val greater : nat -> nat -> bool
let greater a b = int64Greater (int64FromNat a) (int64FromNat b)")

private def probe (p : Profile) : Option Bool :=
  (run p [num, use]).toOption.bind fun b => do
  let get (m x : String) (a : Ty 0) : Option (@Val _ D Fin.elim0 a) :=
    (Shallow.value? b.development [m, x] ⟨0, a⟩).map fun v => v.apply Fin.elim0
  let abs : Int → Int ← get "Use" "magnitude" (.arr Scalar.integer Scalar.integer)
  let wrap : Nat → Nat → Int ← get "Use" "wrap" (.arr .nat (.arr .nat Scalar.integer))
  let gt : Nat → Nat → Bool ← get "Use" "greater" (comparison .nat)
  let u : Nat → Nat → BitVec 64 ← get "Use" "quotient" (.arr .nat (.arr .nat FixedTypes.int64))
  let div : Int → Int → Int ← get "Num" "integerDiv" (binary Scalar.integer)
  let rem : Int → Int → Int ← get "Num" "integerMod" (binary Scalar.integer)
  return abs (-200) == 200 && wrap 2147483647 1 == -2147483648 && wrap 4294967295 1 == 0 &&
    gt 0 (2^64 - 1) && (u (2^64 - 1) 2).toNat == 2^63 - 1 && u 19 0 == 0 &&
    div 5 (-2) == -3 && rem 5 (-2) == -1 && div 3 0 == p.quotient 3 0 && rem 3 0 == p.remainder 3 0

#guard probe hol == some true
#guard probe .isabelle == some true

private def extraFile := ("num_extra.lem", "
open import Num
open import {hol} `ASCIInumbersTheory`
val naturalOfString : string -> natural
val integerDiv_t: integer -> integer -> integer
val integerRem_t: integer -> integer -> integer
val integerRem_f: integer -> integer -> integer")

private def probeExtra : Option Bool :=
  (run hol [num, extraFile]).toOption.bind fun b => do
  let get (x : String) (a : Ty 0) : Option (@Val _ D Fin.elim0 a) :=
    (Shallow.value? b.development ["Num_extra", x] ⟨0, a⟩).map fun v => v.apply Fin.elim0
  let parse : List UInt8 → Nat ← get "naturalOfString" (.arr Scalar.string Scalar.natural)
  let q : Int → Int → Int ← get "integerDiv_t" (binary Scalar.integer)
  let t : Int → Int → Int ← get "integerRem_t" (binary Scalar.integer)
  let f : Int → Int → Int ← get "integerRem_f" (binary Scalar.integer)
  return q (-7) 3 == -3 && t (-7) 3 == 2 && f (-7) 3 == 2 && q 3 0 == 17 && t 3 0 == -4 &&
    parse "4096".toUTF8.data.toList == 4096 && parse "f?A1".toUTF8.data.toList == 5001

#guard probeExtra == some true

private def rejects (p : Profile) (ss : Sources) : Bool :=
  (parseSources ss).isOk && !(run p ss).isOk

#guard rejects .isabelle [num, extraFile]
#guard rejects hol [("other.lem", "val natDiv : nat -> nat -> nat")]
#guard rejects hol [("num.lem", "type int val integerDiv : int -> int -> int")]
#guard rejects hol [("num.lem", "val natDiv : nat -> nat -> nat let natDiv x y = x")]
#guard rejects hol [("num.lem", "type int32 val int32Pow : int32 -> nat -> int32")]
#guard rejects .isabelle [("num.lem", "type int64 val int64Greater : int64 -> int64 -> bool")]
#guard rejects hol [("num.lem", "type int32 val int32Abs : int32 -> int32")]
#guard rejects hol [("num.lem", "type int32 val int32FromNat : nat -> int32 let bad = int32FromNat 1")]

-- The class layer resolves the canonical method and checks its actual
-- instance. A numeral payload alone grants no dictionary.
private def classes (p : Profile) (text : String) : Check (List Bool) :=
  let num := rules p .unit
  let cls := Classes.Adapter.rules p.target
  let scalar := Adapter.rules p.target (FixedTypes.extend .unit)
  let a := (Classes.Adapter.adapter p.target D).combine (Adapter.adapter p.target (FixedTypes.extend .unit)) rfl
  let full := (adapter p .unit).combine a rfl
  let both := Component.right (D := D) (a := num) (b := cls.union scalar rfl) rfl
  let clsIn := (Component.left (a := cls) (b := scalar) rfl).trans both
  let scalarIn := (Component.right (a := cls) (b := scalar) rfl).trans both
  let hooks := (Classes.Adapter.numerals clsIn scalarIn rfl).orElse full.hooks
  (linkSourcesWith _ D hooks [("num.lem", text)]).map fun b => b.development.claims.map Claim.run

private def wordClass := "
class inline ( Numeral 'a ) val fromNumeral : numeral -> 'a end
class ( NumNegate 'a ) val ~ [`numNegate`] : 'a -> 'a end
class ( NumIntegerDivision 'a ) val (div) [`numIntegerDivision`] : 'a -> 'a -> 'a end
type int32
val int32FromNumeral : numeral -> int32
instance (Numeral int32) let fromNumeral n = int32FromNumeral n end
val int32Negate : int32 -> int32
instance (NumNegate int32) let ~ = int32Negate end
val int32Div : int32 -> int32 -> int32
instance ( NumIntegerDivision int32 ) let (div) = int32Div end
val int32Less : int32 -> int32 -> bool
assert highBit : int32Less 2147483648 0
assert wrap : int32Less 4294967296 1
assert negative : int32Less (~1) 0
assert unsigned : int32Less ((~1) div 2) 0"

#guard (classes hol wordClass).toOption == some [true, true, true, false]
#guard (classes .isabelle wordClass).toOption == some [true, true, true, false]
#guard !(classes hol (wordClass.replace "instance (NumNegate int32) let ~ = int32Negate end" "")).isOk

end Silmaril.Logic.Lem.Library.Numbers.Tests
