module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Inferring list operands at a constrained comparator -/

namespace Silmaril.Logic.Lem.Classes.Adapter.ListTests

private def num := "
class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
val natLessEqual : nat -> nat -> bool
class (Ord 'a) val (<=) : 'a -> 'a -> bool end
instance (Ord nat) let (<=) = natLessEqual end
"

-- Use a head comparator to distinguish operand order and exercise
-- dictionary prerequisites independently of the recursive List adapter.
private def order := "
open import Num
val headLE : forall 'a. Ord 'a => list 'a -> list 'a -> bool
let headLE xs ys = match xs with
 | [] -> true
 | x::_ -> match ys with [] -> false | y::_ -> x <= y end
end
instance forall 'a. Ord 'a => (Ord (list 'a))
  let (<=) = headLE
end
"

private def run (t : Surface.Target) (client : String) : Option (List Bool) :=
  (Standard.linkSources t [("num.lem", num), ("client.lem", order ++ client)]).toOption.map
    fun d => d.development.claims.map Elaboration.Claim.run

-- list_ord_3 from library/list.lem at Lem 3802cb04 and nearby variations.
private def calls := "
assert list_ord_3 : ([1] <= [(2:nat)])
assert reversed : [(2:nat)] <= [1]
assert later : [4;1] <= [2;(5:nat)]
assert nested : [[1];[2]] <= [[(3:nat)]]
assert empty : [] <= [(2:nat)]
"

private def rejected := [
  "[1] <= [2]", "[1;true] <= [(2:nat)]", "[1] <= [false;(2:nat)]",
  "[1] <= [(false:nat)]", "[missing] <= [(2:nat)]", "[[1]] <= [(2:nat)]"]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  run t calls == some [true, false, false, true, true] &&
    rejected.all (fun expr => (run t ("assert bad : " ++ expr)).isNone)

end Silmaril.Logic.Lem.Classes.Adapter.ListTests
