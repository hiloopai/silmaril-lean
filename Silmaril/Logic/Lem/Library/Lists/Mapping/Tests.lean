module

public import Silmaril.Logic.Lem.Recursion.Spine.Tests
import Silmaril.Logic.Lem.Library.Lists.Mapping.Thms
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Library.Lists.Mapping.Thms
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Recursion.Spine.Tests

/-! # Comparing saved traversals in small linked worlds -/

namespace Silmaril.Logic.Lem.Library.Lists.Mapping.Tests
open Elaboration

/-- A reduced List fixture with constant control, keeping both tails,
the original public calls and the ASCII spelling of append. -/
@[expose] public def source := Recursion.Spine.Tests.library ++ "
declare ascii_rep function (++) = `append`
val count_map : forall 'a 'b. ('a -> 'b) -> list 'a -> nat -> list 'b
let rec count_map f l ctr = match l with
  | [] -> []
  | hd :: tl -> f hd :: (if true then count_map f tl ctr else map_tr [] f tl)
end
val map : forall 'a 'b. ('a -> 'b) -> list 'a -> list 'b
let map f l = count_map f l 0
val concat : forall 'a. list (list 'a) -> list 'a
let concat = foldr append []"

@[expose] public def numbers := "
class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end"

@[expose] public def files (text : String) :=
  [("num.lem", numbers), ("list.lem", "open import Num\n" ++ text)]

private def run (t : Surface.Target) (s : String) : Check (Bool × Bool) :=
  (Standard.linkSources t (files s)).map fun linked =>
    let w := linked.development.world
    if on : w.rules.isSome then
      ((map? w on).isSome, ((Inline.Check.binary? w.symbolEq on .append).bind (concat? w on)).isSome)
    else (false, false)

private def checks (t : Surface.Target) :=
  [source, source.replace "if true" "if false",
   source.replace "count_map f l 0" "[]",
   source.replace "else map_tr [] f tl" "else []",
   source.replace "[] -> reverse rev_acc" "[] -> rev_acc",
   source.replace "let concat = foldr append []" "let concat xs = []",
   source.replace "x :: (xs' ++ ys)" "xs' ++ ys"].mapM (run t)

-- The negative programs link and retain the same public types.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  (checks t).toOption == some
    [(true,true), (true,true), (false,true), (false,true), (false,true), (true,false), (true,false)]

end Silmaril.Logic.Lem.Library.Lists.Mapping.Tests
