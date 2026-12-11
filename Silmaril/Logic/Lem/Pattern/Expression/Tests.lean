module

import Silmaril.Logic.Lem.Pattern.Expression.Examples.Thms
meta import Silmaril.Logic.Lem.Pattern.Expression.Examples.Thms

/-! # End-to-end tests of scoped, covered Lem expressions and definition clauses -/

namespace Silmaril.Logic.Lem.Pattern.Expression.Tests

open Examples

private def fails {α : Type} (v : Result α) (msg : String) : Bool :=
  match v with
  | .error e => e.message.contains msg
  | .ok _ => false

#guard (run client).toOption == some [true, true, false]
#guard (run "let f (x : bool) = match x with true -> false | false -> true end
  assert a : f false").toOption == some [true]

#guard (run "val f : list bool -> bool
  let f = function [] -> false | [true] -> true | [false] -> false
    | h :: _ :: _ -> h end
  assert nil : f [] assert one : f [false] assert more : f [true; false]").toOption ==
  some [false, false, true]

#guard (run "open import Base
  val f : bool -> (bool * bool) -> bool
  let f = fun x (a, b) -> let (x, y) = (x, a) in if x then id y else b
  assert yes : f true (true, false) assert no : f false (true, false)").toOption ==
  some [true, false]

#guard (run "val f : bool -> bool -> bool -> bool
  let f x y z = match (x, y, z) with (true, true, _) -> false
    | (_, false, r) -> r | (false, true, _) -> true end
  assert a : f true false true assert b : f true true true").toOption == some [true, false]

#guard (run "val small : nat -> bool let small = function
  0 -> true | 1 -> true | n + 2 -> match n with 0 -> true | _ -> false end end
  assert a : small 2 assert b : small 3").toOption == some [true, false]

#guard (run "val f : bool -> bool -> bool
  let f x = function true -> x | false -> false end
  assert outer : f true true assert inner : f true false").toOption == some [true, false]
#guard (run "assert a : (fun (x, y) -> x) (true, false)").toOption == some [true]
#guard (run "assert a : let get ((x, y) : bool * bool) = y in get (false, true)").toOption ==
  some [true]
#guard (run "assert a : let (xs : list bool) = [] in match xs with [] -> true | _ -> false end").toOption ==
  some [true]
#guard (run "import Base assert ok : Base.id (match true with x -> x end)").toOption == some [true]

#guard fails (run "val f : bool -> bool let f = function true -> true end") "coverage unproved"
#guard fails (run "assert a : let [x] = [true] in x") "coverage unproved"
#guard fails (run "val f : list bool -> bool let f [x] = x") "coverage unproved"
#guard fails (run "assert a : match true with true -> false end") "coverage unproved"
#guard fails (run "val f : (bool * bool) -> bool -> bool let f (x,y) x = y") "duplicate pattern"
#guard fails (run "assert a : match [true] with x :: _ -> x | [] -> x end") "unbound value"
#guard fails (run "assert a : match true with x -> x | _ -> missing end") "unbound value"
#guard fails (run "assert a : match true with _ -> 3 end") "inconsistent type"
#guard fails (run "import Base val f : bool -> bool let f Base = Base.zero") "field projection"
#guard fails (run "assert a : match true with _ -> Base.zero end") "unbound module"
#guard fails (run "val f : bool -> bool let f x : nat = 3") "type mismatch"
#guard fails (run "let f = match [] with [] -> true | _ -> false end") "ambiguous type"
#guard fails (run "val f : bool -> bool let f x = f x") "no preceding definition"

#guard [true, false].all fun a => [true, false].all fun b => [true, false].all fun c =>
  (pick clauses a b c).toOption == some (if a then b else c)
#guard fails (pick "let rec pick true _ = true and pick false (_, true) = false"
  true true true) "coverage unproved"
#guard fails (pick "let rec pick a (a, _) = a" true true true) "duplicate pattern"
#guard fails (pick "let rec pick _ _ = true and other _ _ = true" true true true) "inconsistent function"
#guard fails (pick "let rec pick _ _ = true and pick _ = true" true true true) "inconsistent function"

end Silmaril.Logic.Lem.Pattern.Expression.Tests
