module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # An annotated operand with an independent result parameter

The assertion is from reMs Lem 3802cb04, machine_word.lem:1491–1496
(NOTICES/Lem/LICENSE). The test uses a nominal family of Boolean
cells to isolate inference from the interpretation of word sizes.
-/

namespace Silmaril.Logic.Lem.Classes.Adapter.OperandTests

private def num := "
class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
"

private def cells := "
open import Num
type ty4 = | Four
type ty5 = | Five
type ty7 = | Seven
type ty11 = | Eleven
type ty16 = | Sixteen
type mword 'a = Cell of bool
class (Eq 'a) val (=) : 'a -> 'a -> bool end
val contents : forall 'a. mword 'a -> bool
let contents (Cell x) = x
instance forall 'a. (Eq (mword 'a))
  let (=) x y = if contents x then contents y else if contents y then false else true
end
val wordFromNatural : forall 'a. nat -> mword 'a
let wordFromNatural n = Cell true
val word_concat : forall 'a 'b 'c. mword 'a -> mword 'b -> mword 'c
let word_concat x y = Cell (if contents x then contents y else false)
val word_extract : forall 'a 'b. nat -> nat -> mword 'a -> mword 'b
let word_extract lo hi x = Cell (contents x)
"

private def tests := "
assert {ocaml;hol;isabelle} extract_concat_test :
  let x : mword ty16 = wordFromNatural 1234 in
  word_concat ((word_extract 11 15 x) : mword ty5)
              ((word_concat ((word_extract 4 10 x) : mword ty7)
                            ((word_extract 0 3 x) : mword ty4)) : mword ty11)
               = x
assert reversed : (Cell true : mword ty16) =
  word_concat (Cell true : mword ty5) (Cell false : mword ty11)
"

private def rejected := [
  "word_concat (Cell true : mword ty5) (Cell true : mword ty11) = Cell true",
  "word_concat (Cell true : mword ty5) (Cell true : mword ty11) = true",
  "word_concat (false : mword ty5) (Cell true : mword ty11) = (Cell true : mword ty16)",
  "word_concat (Cell true : mword ty5) (missing : mword ty11) = (Cell true : mword ty16)"]

private def run (t : Surface.Target) (src : String) : Option (List Bool) :=
  (Standard.linkSources t [("num.lem", num), ("cells.lem", cells ++ src)]).toOption.map
    fun b => b.development.claims.map Elaboration.Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  run t tests == some [true, false] && rejected.all fun e => (run t ("assert bad : " ++ e)).isNone

end Silmaril.Logic.Lem.Classes.Adapter.OperandTests
