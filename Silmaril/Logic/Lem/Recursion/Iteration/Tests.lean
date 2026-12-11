module

import Silmaril.Logic.Lem.Recursion.Iteration.Thms
import Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # A user class with an observable stopping test -/

namespace Silmaril.Logic.Lem.Recursion.Iteration.Tests

private def mark := "class (Mark 'a)
  val marked : 'a -> bool
end
instance (Mark bool)
  let marked x = x
end
"

private def budget := mark ++ "val search : forall 'a. Mark 'a => nat -> ('a -> 'a) -> 'a -> 'a
let rec search n f x =
  match n with
  | 0 -> x
  | m+1 -> if marked x then x else search m f (f x)
  end
declare {isabelle} termination_argument search = automatic
assert zero : search 0 (fun b -> true) false
assert one : search 1 (fun b -> true) false
assert stop : search 1 (fun b -> false) true
assert stuck : search 3 (fun b -> b) false"

private def infinite := mark ++ "val search : forall 'a. Mark 'a => ('a -> 'a) -> 'a -> 'a
let rec search f x = if marked x then x else search f (f x)
declare {isabelle} termination_argument search = automatic"

private def inputs (s : String) := [
  ("num.lem", "class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end"),
  ("search.lem", "open import Num\n" ++ s)]

private def run (s : String) (t : Surface.Target) :=
  (Lem.Standard.linkSources t (inputs s)).map fun p => p.development.claims.map (·.run)

private def observed (s : String) (expected : List Bool) :=
  [Surface.Target.hol, .isabelle].all fun t => (run s t).toOption == some expected

private def rejects (s why : String) :=
  (Elaboration.parseSources (inputs s)).isOk && [Surface.Target.hol, .isabelle].all fun t =>
    match run s t with
    | .error e => e.message.contains why
    | .ok _ => false

#guard observed budget [false, true, true, false]
#guard observed (budget.replace "marked x = x" "marked x = true") [false, false, true, false]
#guard rejects (budget.replace "search m f" "search n f") "certify"
#guard rejects (budget.replace "search m f" "search m (fun y -> y)") "certify"
#guard rejects (budget.replace "m+1" "m+2") "exhaustive"
#guard rejects (budget.replace "0 -> x" "0 -> f x") "certify"
#guard rejects infinite "full predicates"
#guard rejects (infinite.replace "search f (f x)" "f (search f (f x))") "certify"
#guard rejects (infinite.replace "marked x then" "marked (search f x) then") "certify"
#guard rejects (infinite.replace "search f (f x)" "search f (search f x)") "certify"

end Silmaril.Logic.Lem.Recursion.Iteration.Tests
