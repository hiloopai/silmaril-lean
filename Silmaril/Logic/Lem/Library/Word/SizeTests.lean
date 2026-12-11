module

public import Silmaril.Logic.Lem.Library.Word.Clients
meta import Silmaril.Logic.Lem.Library.Word.Clients

namespace Silmaril.Logic.Lem.Library.Word.SizeTests
open Elaboration Clients

private def machine := "
open import Num
type mword 'a
class (Size 'a) val size : nat end
val native_size : forall 'a. nat
let inline {isabelle;hol} size = native_size
type itself 'a
val the_value : forall 'a. itself 'a
val size_itself : forall 'a. Size 'a => itself 'a -> nat
let size_itself x = size
val size_test_fn : forall 'a. Size 'a => mword 'a -> nat
let size_test_fn _ = size
type ty8
instance (Size ty8) let size = 8 end
val wordFromBitlist : forall 'a. Size 'a => list bool -> mword 'a
declare hol target_rep function wordFromBitlist = `bitstring$v2w`
declare isabelle target_rep function wordFromBitlist = `of_bl`
val signExtend : forall 'a 'b. Size 'b => mword 'a -> mword 'b
val zeroExtend : forall 'a 'b. Size 'b => mword 'a -> mword 'b
val wordFromNumeral : forall 'a. Size 'a => numeral -> mword 'a
instance forall 'a. Size 'a => (Numeral (mword 'a))
  let fromNumeral n = wordFromNumeral n
end
val msb : forall 'a. mword 'a -> bool
val lsb : forall 'a. mword 'a -> bool"

@[expose] public def client := "
open import Machine_word Num
let bits : mword ty8 = wordFromBitlist [true;false;true]
let full : mword ty8 = 255
let neg : mword ty8 = signExtend full
let pos : mword ty8 = zeroExtend bits
assert high : msb neg
assert low : lsb pos
assert short : msb bits
assert lengthWitness : natLess 7 (size_itself (the_value : itself ty8))
assert width : natLess (size_test_fn full) 9"

private def test (b : Backend) (src := machine) :=
  (parseSources [("num.lem", num ++ " val natLess : nat -> nat -> bool"),
    ("machine_word.lem", src), ("client.lem", client)]).bind (run b)

#guard (test hol).toOption == some [true, true, false, true, true]
#guard (test .isabelle).toOption == some [true, true, false, true, true]
-- The inline target method takes precedence over a differing dictionary payload.
#guard (test hol (machine.replace "size = 8" "size = 1")).toOption == some [true, true, false, true, true]
#guard (test hol ((machine.replace "size = 8" "size = 1").replace
  "let inline {isabelle;hol} size = native_size" "")).toOption == some [true, true, false, false, true]
#guard !(test hol (machine.replace "instance (Size ty8) let size = 8 end" "")).isOk
#guard !(test hol (machine.replace "Size 'b =>" "Size 'a =>")).isOk
#guard !(test .isabelle (machine.replace "Size 'a => list" "list")).isOk
#guard !(test hol (machine.replace "val size : nat" "val different : nat")).isOk

#guard (catalogue.map Symbol.key).eraseDups.length == 62
#guard (find? .isabelle ["Machine_word", "wordFromNatural"]).isNone
#guard !(test .isabelle (machine.replace "`of_bl`" "`to_bl`")).isOk

-- The count is a second word. Its unsigned conversion must occur
-- exactly on the second formal, even if the template is alpha-renamed.
private def shifted := "open import Num
val (lsl) : int32 -> int32 -> int32
declare isabelle target_rep function (lsl) x y = ``x `<<` (`unat` y)"

private def compatible (b : Backend) (text : String) (file := "bitwiseCompatibility.lem") :=
  ((parseSources [("num.lem", "type int32"), (file, text)]).bind (run b)).isOk

#guard compatible .isabelle shifted
#guard compatible hol shifted
#guard !(compatible .isabelle (shifted.replace "``x `<<` (`unat` y)" "``y `<<` (`unat` x)"))
#guard !(compatible .isabelle (shifted.replace "int32 -> int32 ->" "int32 -> nat ->"))
#guard !(compatible .isabelle (shifted.replace "declare isabelle" "declare ocaml"))
#guard !(compatible .isabelle shifted "other.lem")
#guard !(compatible hol (shifted ++ "\nlet copy = (lsl)"))

-- The different-width tests in the release. Both casts may narrow.
example : (130#8).signExtend 16 = BitVec.ofInt 16 (-126) ∧
    (130#8).setWidth 16 = 130#16 := by decide
example : (130#8).signExtend 7 = 2#7 ∧ (130#8).setWidth 7 = 2#7 := by decide

end Silmaril.Logic.Lem.Library.Word.SizeTests
