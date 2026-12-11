module

import Silmaril.Logic.Lem.Recursion.Source.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Mutual natural recursion with real class instances -/

namespace Silmaril.Logic.Lem.Recursion.Source.NaturalTests

private def num := "open import Basic_classes
class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
class (NumMinus 'a) val (-) : 'a -> 'a -> 'a end
val natFromNumeral : numeral -> nat
val natLessEqual : nat -> nat -> bool
val natAdd : nat -> nat -> nat
val natMinus : nat -> nat -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
instance (Ord nat) let (<=) = natLessEqual end
instance (NumMinus nat) let (-) = natMinus end"

private def text := "let neg x = if x then false else true
let rec a (0:nat) = true
    and b 0 = false
    and a (k+1) = neg (b k)
    and b (k+1) = neg (a k)
declare {hol; isabelle} termination_argument a = automatic
declare {hol; isabelle} termination_argument b = automatic"

private def run (t : Surface.Target) (src lib : String) :=
  (Lem.Standard.linkSources t [
    ("basic_classes.lem", "class (Ord 'a) val (<=) : 'a -> 'a -> bool end"),
    ("num.lem", lib),
    ("test.lem", "open import Basic_classes Num\n" ++ src)]).map fun d =>
      d.development.claims.map (·.run)

private def accepts (src : String) (expected : List Bool) : Bool :=
  [Surface.Target.hol, .isabelle].all fun t => (run t src num).toOption == some expected

private def rejects (src why : String) (lib := num) : Bool :=
  [Surface.Target.hol, .isabelle].all fun t =>
    match run t src lib with
    | .error e => e.message.contains why
    | .ok _ => false

-- Both steps negate the other answer, exactly as in the manual.
#guard accepts ((text.replace "let neg" "let inline neg") ++ " assert p : a 2") [true]
#guard accepts (text ++ " assert x : a 0 assert y : b 0 assert p : a 7 assert q : b 8")
  [true, false, true, false]
#guard accepts ("module M = struct val b : nat -> bool " ++ text ++ " end assert z : M.b 3") [false]
#guard accepts ("val a : nat -> bool " ++ text.replace "(0:nat)" "0" ++ " assert z : a 4") [true]
#guard rejects (text.replace "(0:nat)" "0") "infer"
#guard rejects (text.replace "neg (a k)" "false") "infer"
#guard rejects (text.replace "neg (b k)" "neg (b (natAdd k k))") "decrease"
#guard rejects (text.replace "a (k+1)" "a (k+2)") "pattern"
#guard rejects ("val a : bool -> bool " ++ text) "type mismatch"
#guard rejects ("let (<=) x y = true " ++ text) "comparison"
#guard rejects ("let (+) x y = y " ++ text) "shadowed"
#guard rejects ("let (-) x y = y " ++ text) "subtraction"
#guard rejects text "subtraction" (num.replace "(-) = natMinus" "(-) x y = y")
#guard rejects text "comparison" (num.replace "(<=) = natLessEqual" "(<=) x y = true")
#guard rejects text "Numeral" (num.replace "n = natFromNumeral n" "n = natMinus (natFromNumeral n) (natFromNumeral n)")

end Silmaril.Logic.Lem.Recursion.Source.NaturalTests
