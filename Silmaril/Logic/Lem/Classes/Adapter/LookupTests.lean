module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Inferring function operands across a pattern binder

The signatures, definitions and three lookup assertions come from
Lem library/list.lem, lines 859–871 (3802cb04, NOTICES/Lem/LICENSE).
The dependencies provide checked definitions of find and equality.
-/

namespace Silmaril.Logic.Lem.Classes.Adapter.LookupTests

private def maybeSrc := "
type maybe 'a = Nothing | Just of 'a
val map : forall 'a 'b. ('a -> 'b) -> maybe 'a -> maybe 'b
let map f v = match v with Nothing -> Nothing | Just x -> Just (f x) end
val snd : forall 'a 'b. 'a * 'b -> 'b
let snd (x, y) = y
"

private def pre := "
open import Maybe
val find : forall 'a. ('a -> bool) -> list 'a -> maybe 'a
let rec find p xs = match xs with
 | [] -> Nothing
 | h :: t -> if p h then Just h else find p t
end
declare termination_argument find = automatic
val lookupBy : forall 'a 'b. ('a -> 'a -> bool) -> 'a -> list ('a * 'b) -> maybe 'b
"

private def lookupSrc := "let lookupBy eq k m = Maybe.map (fun x -> snd x) (find (fun (k', _) -> eq k k') m)"

private def client := "
let same x y = if x then y else if y then false else true
val result : maybe bool -> bool
let result x = match x with Nothing -> false | Just y -> y end
assert hit : result (lookupBy same true [(false,false);(true,true);(true,false)])
assert miss : result (lookupBy same true [(false,true)])
"

private def run (t : Surface.Target) (src : String) :=
  (Standard.linkSources t [("maybe.lem", maybeSrc), ("assoc.lem", pre ++ src)]).map
    fun b => b.development.claims.map Elaboration.Claim.run

private def rejected := [
  lookupSrc.replace "eq k k'" "eq k missing",
  lookupSrc.replace "(k', _)" "(k', k')",
  lookupSrc.replace "(k', _)" "(_, k')",
  lookupSrc.replace "snd x" "true"]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t (lookupSrc ++ client)).toOption == some [true, false] &&
    rejected.all fun src => !(run t src).isOk

private def num := "
class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
val natLess : nat -> nat -> bool
class (Eq 'a) val (=) : 'a -> 'a -> bool end
instance (Eq nat) let (=) x y = if natLess x y then false else if natLess y x then false else true end
"

private def eqMaybe := "
instance forall 'a. Eq 'a => (Eq (maybe 'a))
  let (=) x y = match x with
  | Nothing -> match y with Nothing -> true | Just _ -> false end
  | Just a -> match y with Nothing -> false | Just b -> a = b end
  end
end
"

private def spec := "
val lookup   : forall 'a 'b. Eq 'a              => 'a -> list ('a * 'b) -> maybe 'b
let inline lookup = lookupBy (=)
"

private def claims := "
assert lookup_1 : (lookup (3:nat) ([(4, (5:nat)); (3, 4); (1,2); (3, 5)]) = Just 4)
assert lookup_2 : (lookup (8:nat) ([(4, (5:nat)); (3, 4); (1,2); (3, 5)]) = Nothing)
assert lookup_3 : (lookup (1:nat) ([(4, (5:nat)); (3, 4); (1,2); (3, 5)]) = Just 2)
"

private def numbers (t : Surface.Target) (tests : String) :=
  (Standard.linkSources t [("maybe.lem", maybeSrc), ("num.lem", num),
    ("assoc.lem", "open import Num " ++ pre ++ lookupSrc ++ eqMaybe ++ spec ++ tests)]).map
    fun b => b.development.claims.map Elaboration.Claim.run

private def illTyped := [
  claims.replace "(5:nat)" "5",
  claims.replace "(1,2)" "(true,2)",
  claims.replace "(1,2)" "(1,missing)",
  claims.replace "(1,2)" "(1,2,3)"]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (numbers t claims).toOption == some [true, true, true] &&
    (numbers t (claims.replace "Just 4" "Just 5")).toOption == some [false, true, true] &&
    illTyped.all fun bad => !(numbers t bad).isOk

end Silmaril.Logic.Lem.Classes.Adapter.LookupTests
