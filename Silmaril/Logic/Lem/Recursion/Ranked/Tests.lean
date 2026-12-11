module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Pinned string helpers with executable numeral and arithmetic dictionaries

Source excerpts from library/string_extra.lem at 3802cb0, lines 40–47
and 60–67. See NOTICES/Lem/LICENSE. The small equality dictionary
uses the two comparisons to avoid polymorphic classical equality. -/

namespace Silmaril.Logic.Lem.Recursion.Ranked.Tests
open Core Elaboration
private def num := "type natural
class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
class (Eq 'a) val (=) : 'a -> 'a -> bool end
class (NumDivision 'a) val (/) : 'a -> 'a -> 'a end
class (NumMod 'a) val (mod) : 'a -> 'a -> 'a end
class (NumAdd 'a) val (+) : 'a -> 'a -> 'a end
val natFromNatural : natural -> nat
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
val natLessEqual : nat -> nat -> bool
instance (Eq nat) let (=) x y = if natLessEqual x y then natLessEqual y x else false end
val natAdd : nat -> nat -> nat
val natDiv : nat -> nat -> nat
instance (NumDivision nat) let (/) = natDiv end
val natMod : nat -> nat -> nat
instance (NumMod nat) let (mod) = natMod end
instance (NumAdd nat) let (+) = natAdd end
val naturalFromNumeral : numeral -> natural
instance (Numeral natural) let fromNumeral n = naturalFromNumeral n end
val naturalLessEqual : natural -> natural -> bool
instance (Eq natural) let (=) x y = if naturalLessEqual x y then naturalLessEqual y x else false end
val naturalDiv : natural -> natural -> natural
instance (NumDivision natural) let (/) = naturalDiv end
val naturalMod : natural -> natural -> natural
instance (NumMod natural) let (mod) = naturalMod end
val naturalAdd : natural -> natural -> natural
instance (NumAdd natural) let (+) = naturalAdd end"

private def natHelper := "val stringFromNatHelper : nat -> list char -> list char
let rec stringFromNatHelper n acc =
  if n = 0 then
    acc
  else
    stringFromNatHelper (n / 10) (chr (n mod 10 + 48) :: acc)

declare {isabelle} termination_argument stringFromNatHelper = automatic"

private def naturalHelper := "val stringFromNaturalHelper : natural -> list char -> list char
let rec stringFromNaturalHelper n acc =
  if n = 0 then
    acc
  else
    stringFromNaturalHelper (n / 10) (chr (natFromNatural (n mod 10 + 48)) :: acc)

declare {isabelle} termination_argument stringFromNaturalHelper = automatic"

private def sources (n bodies : String) : Sources :=
  [("num.lem", n), ("list.lem", "val (::) : forall 'a. 'a -> list 'a -> list 'a"),
   ("string_extra.lem", "open import Num List\nval chr : nat -> char\n" ++ bodies)]

private def read {t ss} (d : Lem.Standard.Linked t ss) (name : String) (a : Ty 0) :
    Check (@Val 0 (Library.Scalar.types d.prepared.types) Fin.elim0 a) := do
  let u ← d.development.exported ⟨⟨default, "String_extra"⟩, [⟨default, name⟩]⟩ a
  let h := d.development.files.extension.types_eq.trans d.prepared.scalars.eq_types.symm
  return @Term.value _ (Library.Scalar.types d.prepared.types) _ _ (d.development.world.runtimeAt h) u.term Fin.elim0

private def bytes : Ty 0 := .list Library.Scalar.char

private def probe (t : Surface.Target) : Check Bool :=
  (Lem.Standard.linkSources t (sources num (natHelper ++ "\n" ++ naturalHelper))).bind fun d => do
    let nat : Nat → List UInt8 → List UInt8 ← read d "stringFromNatHelper" (.arr .nat (.arr bytes bytes))
    let natural : Nat → List UInt8 → List UInt8 ←
      read d "stringFromNaturalHelper" (.arr Library.Scalar.natural (.arr bytes bytes))
    let suffix := [0, 255]
    return [nat, natural].all fun f => f 0 suffix == suffix && f 9 [] == [57] &&
      f 10021 suffix == [49, 48, 48, 50, 49, 0, 255] && f (10^30) suffix == 49 :: List.replicate 30 48 ++ suffix

#guard [Surface.Target.hol, .isabelle].all fun t => (probe t).toOption == some true

private def fails (t : Surface.Target) (n body msg : String) : Bool :=
  match Lem.Standard.linkSources t (sources n body) with
  | .ok _ => false
  | .error e => e.message.contains msg

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let bad := "cannot certify decreasing division"
  fails t num (natHelper.replace "n / 10" "n") bad &&
  fails t num (natHelper.replace "n / 10" "n / 1") bad &&
  fails t num (natHelper.replace "n / 10" "n / 0") bad &&
  fails t num (natHelper.replace "n / 10" "n + 10") bad &&
  fails t num (natHelper.replace "n = 0" "n = 1") bad &&
  fails t (num.replace "let (/) = natDiv" "let (/) = natAdd") natHelper bad &&
  fails t (num.replace "let (/) = naturalDiv" "let (/) x y = x") naturalHelper bad

private def halve := "val parity : nat -> bool -> bool
let rec parity n acc =
  if n = 0 then acc else parity (n / 2) (if acc then false else true)"

private def parity (t : Surface.Target) : Check Bool :=
  (Lem.Standard.linkSources t (sources num halve)).bind fun d => do
    let f : Nat → Bool → Bool ← read d "parity" (.arr .nat (.arr .bool .bool))
    return f 7 false && !(f 8 false) && f 8 true

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (parity t).toOption == some true &&
  fails t num (halve.replace "n = 0" "acc") "guard depends on accumulator" &&
  fails t num (halve.replace "n / 2" "if acc then n else n / 2") "input depends on accumulator"

/-- A name is no equality certificate. This instance stops at
positive inputs too. Only the guard in the source has that behavior. -/
private def early (t : Surface.Target) : Check Bool :=
  let prelude := num.replace
    "if natLessEqual x y then natLessEqual y x else false" "natLessEqual x 3"
  (Lem.Standard.linkSources t (sources prelude halve)).bind fun d => do
    let f : Nat → Bool → Bool ← read d "parity" (.arr .nat (.arr .bool .bool))
    return !f 1 false && f 3 true && f 4 false && !f 8 false

#guard [Surface.Target.hol, .isabelle].all fun t => (early t).toOption == some true

end Silmaril.Logic.Lem.Recursion.Ranked.Tests
