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
  "let [x] = [true]",
  "val f : bool -> bool let rec f b = match b with true -> f b end"]

#guard [Surface.Target.hol, .isabelle].all fun t => bad.all fun src =>
  (parseSources [("test.lem", src)]).isOk && !(test t src).isOk

end Silmaril.Logic.Lem.Pattern.Partial.Tests
