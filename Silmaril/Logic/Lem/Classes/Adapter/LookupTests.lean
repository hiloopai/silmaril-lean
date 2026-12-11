module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Inferring function operands across a pattern binder

The signature and definition of `lookupBy` come from the pinned Lem
library/list.lem, lines 860 and 863 (3802cb04, NOTICES/Lem/LICENSE).
The small dependency supplies ordinary checked definitions.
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

end Silmaril.Logic.Lem.Classes.Adapter.LookupTests
