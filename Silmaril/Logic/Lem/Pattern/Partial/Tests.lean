module

import Silmaril.Logic.Lem.Pattern.Partial.Standard
meta import Silmaril.Logic.Lem.Pattern.Partial.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Strict admission, partial rows, scope and legitimate point values -/

namespace Silmaril.Logic.Lem.Pattern.Partial.Tests
open Core Elaboration
open scoped Shallow

private def files := lem_files% ["head.lem" => "val pick : forall 'a. list 'a -> 'a
  let pick xs = match xs with x :: _ -> x end"]
private def p := (lem_prepare% .hol files.val).val
private def d := lem_link% files with p.pointRules p.types p.pointHooks
private def ref := lem_export% d.development ["Head", "pick"] ⟨1, .arr (.list (.param 0)) (.param 0)⟩
private def pick (A : HOL.Pointed) : List A.carrier → A.carrier := lem_at% ref [A]

example (A : HOL.Pointed) (x : A.carrier) (xs : List A.carrier) : pick A (x :: xs) = x := by lem_rfl
example (A : HOL.Pointed) : pick A [] = A.point := by lem_rfl
example : (linkFilesWith p.rules p.types p.hooks files.val).isOk = false := by lem_rfl

private def test (t : Surface.Target) (src : String) : Check (List Bool) := do
  let fs ← parseSources [("test.lem", src)]
  match Standard.prepare t fs with
  | .error e => .error e
  | .ok p => (linkFilesWith p.pointRules p.types p.pointHooks fs).map fun b => b.claims.map Claim.run

private def rows := "
  val proj : bool -> list bool -> bool
  let proj x xs = match xs with x :: _ -> x | [false] -> true end
  assert shadow : proj false [true]
  assert first : proj true [false]
  assert miss : proj true []
  assert nested : let b = match false with true -> true end in
    match b with false -> true end"

private def image (guard : String) := "
  type maybe 'a = Nothing | Just of 'a
  val choose : bool -> maybe bool
  let choose b = if b then Just true else Nothing
  let result = { match choose b with Just x -> x end | forall (b IN {true; false}) | " ++ guard ++ " }
  assert yes : exists (x IN result). x
  assert no : exists (x IN result). if x then false else true"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (test t rows).toOption == some [true, false, false, true] &&
  (test t (image "match choose b with Just _ -> true | Nothing -> false end")).toOption == some [true, false] &&
  (test t (image "true")).toOption == some [true, true]

private def bad := [
  "let x = match true with true -> true | true -> missing end",
  "let x = match (true,false) with (a,a) -> a end",
  "let x = match (true,false,true) with (a,(b,c)) -> a end",
  "let x = match true with true -> (true,false,true) | true -> (true,(false,true)) end",
  "let x = match [true] with [y] -> y | [] -> y end",
  "val f : list bool -> bool let f = function [x] -> x end",
  "let [x] = [true; false]",
  "val f : bool -> bool let rec f b = match b with true -> f b end"]

#guard [Surface.Target.hol, .isabelle].all fun t => bad.all fun src =>
  (parseSources [("test.lem", src)]).isOk && !(test t src).isOk

end Silmaril.Logic.Lem.Pattern.Partial.Tests

namespace Silmaril.Logic.Lem.Pattern.Partial.Tests
open Core Elaboration
open scoped Shallow

private def pair := lem_files% ["pair.lem" => "
  val first : bool -> (bool * list bool) -> bool -> bool * bool * bool
  let first a (b, []) c = (a,b,c)"]
private def plan := (lem_prepare% .hol pair.val).val
private def triple := lem_link% pair with plan.parameterRules plan.types plan.parameterHooks
private def first := lem_export% triple.development ["Pair", "first"]
  ⟨0, .arr .bool (.arr (.prod .bool (.list .bool)) (.arr .bool (.prod .bool (.prod .bool .bool))))⟩

example (a b c : Bool) : first.apply Fin.elim0 a (b, []) c = (a, b, c) := by lem_rfl
example (a b c d : Bool) : first.apply Fin.elim0 a (b, [d]) c = (false, false, false) := by lem_rfl

private def sample (t : Surface.Target) (optional : Bool) (src : String) : Check (List Bool) := do
  let fs ← parseSources [
    ("variant.lem", "type box 'a = Left of 'a | Right of 'a"),
    ("other.lem", "type box 'a = Left of 'a | Right of 'a"),
    ("test.lem", "open import Variant import Other " ++ src)]
  match Standard.prepare t fs with
  | .error e => .error e
  | .ok p =>
    if optional then (linkFilesWith p.parameterRules p.types p.parameterHooks fs).map fun b => b.claims.map Claim.run
    else (linkFilesWith p.rules p.types p.hooks fs).map fun b => b.claims.map Claim.run

private def lets := "
  val unwrap : forall 'a. 'a -> 'a
  let unwrap y = let Left x = Variant.Left y in x
  assert yes : unwrap true
  assert no : unwrap false"

private def listLets := "
  val second : forall 'a. 'a -> 'a -> 'a
  let second x y = let [x; z] = [y; x] in z
  let ordered = let ([x; _; z] as xs) = [false; false; true] in if x then false else z
  let empty = let [] = ([] : list bool) in true
  let head = let (x :: _) = [false; true] in x
  assert yes : second true false
  assert no : second false true
  assert order : ordered
  assert zero : empty
  assert first : head"

private def rejected := [
  "let x = let [y] = [true; false] in y",
  "let x = let [a;b] = [true] in a",
  "let x = let [true] = [false] in true",
  "let x = let [true] = [true] in true",
  "let x = let [[]] = [[false]] in true",
  "let x = let [a;a] = [true;false] in a",
  "let x = let [a] = [true] in missing",
  "val f : list bool -> bool let f xs = let [x] = xs in x",
  "let x = match [true] with [y] -> y end",
  "let x = let Left y = Right true in y",
  "let x = let Left y = Other.Left true in y",
  "let x = let Left (y : nat) = Variant.Left true in y",
  "let x = let Left [] = Left [true] in true",
  "let x = let Left y = Left true in missing",
  "val f : (bool -> box bool) -> bool let f Left = let (Variant.Left y) = Left true in y",
  "val f : box bool -> bool let f v = let Left y = v in y",
  "let x = match true with true -> true end",
  "let [x] = [true; false]",
  "val f : list bool -> bool let f = function [x] -> x end",
  "val f : bool * bool * list bool -> bool let f (x,(y,[])) = x",
  "val f : bool -> (bool * list bool) -> bool let f x (x,[]) = x",
  "val f : bool * list bool -> bool let f (x,[]) = missing",
  "val f : list bool -> bool let rec f [] = f []"]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  [true, false].all fun opt =>
    (sample t opt listLets).toOption == some [true, false, true, true, false] &&
    (sample t opt lets).toOption == some [true, false] && rejected.all fun src =>
      (parseSources [("test.lem", src)]).isOk && !(sample t opt src).isOk

end Silmaril.Logic.Lem.Pattern.Partial.Tests
