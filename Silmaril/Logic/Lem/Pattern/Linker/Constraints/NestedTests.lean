module

import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Closed proposals for original nested matches on recursive types -/

namespace Silmaril.Logic.Lem.Pattern.Linker.Constraints.NestedTests
open scoped Shallow

-- Check the literal files and the missing family of inputs in the kernel.
private def fs := lem_files% ["p.lem" => "type tree 'a = Leaf of 'a | Node of tree 'a * tree 'a
  let choose t = match t with
    | Leaf x -> x
    | Node (Leaf x) y -> match y with Leaf y -> if y then x else false | Node _ _ -> x end
    | Node (Node _ _) (Leaf x) -> x | Node (Node _ _) (Node _ _) -> false end"]
private def missing := lem_files% ["p.lem" => "type tree 'a = Leaf of 'a | Node of tree 'a * tree 'a
  let choose t = match t with
    | Leaf x -> x
    | Node (Leaf x) y -> match y with Leaf y -> if y then x else false | Node _ _ -> x end
    | Node (Node _ _) (Leaf x) -> x end"]
private def diagnostic (xs : List Surface.File) : Option String :=
  match Standard.linkFiles .hol xs with
  | .ok _ => none
  | .error e => some e.message

example : diagnostic fs.val = none := by lem_rfl
example : diagnostic missing.val = some "pattern coverage unproved" := by lem_rfl

-- Check the actual compiled value on lists of arbitrary length.
private def listCases := lem_files% ["p.lem" => "
  let pick xs = match xs with
    | [] -> false
    | [v] -> v
    | v :: w :: _ -> match v with true -> w | false -> false end
  end"]
private def linked := lem_standard% listCases .hol
private def ref := lem_export% linked.development ["P", "pick"] ⟨0, .arr (.list .bool) .bool⟩
private def pickList : List Bool → Bool := lem_at% ref []

example : pickList [] = false := by lem_rfl
example (u : Bool) : pickList [u] = u := by lem_rfl
example (u v : Bool) (tail : List Bool) : pickList (u :: v :: tail) = (u && v) := by cases u <;> lem_rfl

private def decls := "
  type box 'a = Empty | Full of 'a
  class (Join 'a) val join : 'a -> 'a -> 'a end"
private def inst := " instance (Join bool) let join x y = if x then y else false end"
private def rows := "
  let f t = match t with Empty -> false | Full Empty -> true | Full (Full y) -> join y y end"
private def probes := "
  assert a : f Empty
  assert b : f (Full Empty)
  assert c : f (Full (Full true))
  assert d : f (Full (Full false))
  assert e : let g p = match p with Full x -> join x x | Empty -> false end in g (Full true)
  assert localFn : let g = function Empty -> false | Full x -> join x x end in g (Full true)
  assert g : match Empty with Empty -> true | Full x -> join x x end"

private def run (t : Surface.Target) (src : String) :=
  (Standard.linkSources t [("p.lem", decls ++ src)]).map fun d =>
    d.development.claims.map Elaboration.Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t (inst ++ rows ++ probes)).toOption == some [false, true, true, false, true, true, true]

-- A scheme alone cannot justify a dictionary or scope. Check even
-- an unreachable method use, and never guess a hidden argument to Empty.
private def bad := [rows,
  " let f t = match t with _ -> true | Full y -> join y y end",
  inst ++ " let f t = match t with Empty -> join y y | Full y -> true end",
  inst ++ " let f t = match t with Empty -> false | Full (x,x) -> join x x end",
  inst ++ " let f t = match Empty with Empty -> false | Full _ -> join t t end"]

#guard [Surface.Target.hol, .isabelle].all fun t => bad.all fun src =>
  (Elaboration.parseSources [("p.lem", decls ++ src)]).isOk && !(run t src).isOk

end Silmaril.Logic.Lem.Pattern.Linker.Constraints.NestedTests
