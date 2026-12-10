module

import Silmaril.Logic.Lem.Pattern.Linker.TupleTests
meta import Silmaril.Logic.Lem.Pattern.Linker.TupleTests

/-! Replay the whole pinned Bool file and the ordering definitions and
tuple instances from Basic_classes. See patterns.sh. -/

open Silmaril.Logic.Lem

/-- These inclusive ranges copy the selected declarations without rewriting them. -/
private def comparisons (lines : List String) : String :=
  let ranges := [(5, 10), (86, 129), (142, 157), (198, 204), (263, 265), (280, 289),
    (328, 352), (366, 386), (399, 420), (433, 454), (467, 489)]
  String.intercalate "\n" (ranges.flatMap fun (first, last) =>
    (lines.drop (first - 1)).take (last - first + 1))

private def tuple (xs : List String) : String :=
  "(" ++ String.intercalate ", " xs ++ ")"

/-- Exercise equality and the first difference at every position. All
subsequent differences point in the opposite direction. -/
private def probes (name : String) (n : Nat) : List String :=
  let cmp := name ++ "Compare " ++ String.join (List.replicate n "boolCompare ")
  let row (tag a b : String) := s!"orderingIs{tag} ({cmp}{a} {b})"
  let zero := tuple (List.replicate n "false")
  row "Equal" zero zero :: (List.range n).flatMap fun i =>
    let a := tuple ((List.range n).map fun j => if j > i then "true" else "false")
    let b := tuple ((List.range n).map fun j => if j = i then "true" else "false")
    [row "Less" a b, row "Greater" b a]

/-- Drive every Ord method through an imported instance. The two tuples
agree until the last position. Include both outcomes of each Boolean test. -/
private def methods (n : Nat) : List String :=
  let x := tuple (List.replicate n "false")
  let y := tuple (List.replicate (n - 1) "false" ++ ["true"])
  [s!"orderingIsLess (compare {x} {y})", s!"orderingIsGreater (compare {y} {x})",
   s!"{x} < {y}", s!"not ({x} < {x})", s!"{y} > {x}", s!"not ({y} > {y})",
   s!"{x} <= {x}", s!"not ({y} <= {x})", s!"{y} >= {y}", s!"not ({x} >= {y})"]

private def client : String :=
  let names := ["pair", "triple", "quadruple", "quintuple", "sextuple"]
  let rows := names.zipIdx.flatMap fun (name, i) => probes name (i + 2) ++ methods (i + 2)
  "open import Bool Basic_classes
    instance (Ord bool)
      let compare = boolCompare
      let (<)  x y = orderingIsLess (boolCompare x y)
      let (<=) x y = orderingIsLessEqual (boolCompare x y)
      let (>)  x y = orderingIsGreater (boolCompare x y)
      let (>=) x y = orderingIsGreaterEqual (boolCompare x y)
    end
    let yes x y = true
    let no x y = false
    assert priority : orderingIsLess (genericCompare yes yes false true)
    assert repeated : orderingIsEqual (genericCompare no yes LT GT)
    assert fallback : orderingIsGreater (genericCompare no no (true,false,true) (false,true,false))
  " ++ String.intercalate "\n"
    (rows.zipIdx.map fun (e, i) => s!"assert cmp{i} : {e}")

public def main (args : List String) : IO Unit := do
  if args == ["--client"] then return ← IO.println client
  if let ["--conflicts", dir] := args then
    for (src, i) in Pattern.Linker.TupleTests.conflicts.zipIdx do
      IO.FS.writeFile (System.FilePath.mk dir / s!"conflict{i}.lem") src
    return
  let [dir] := args | throw (IO.userError "expected the pinned Lem library directory")
  let bool ← IO.FS.readFile (dir ++ "/bool.lem")
  let basic ← IO.FS.readFile (dir ++ "/basic_classes.lem")
  let files := [("bool.lem", bool), ("basic_classes.lem", comparisons (basic.splitOn "\n")),
    ("use.lem", client)]
  for target in [Surface.Target.hol, .isabelle] do
    let results ← IO.ofExcept (Pattern.Linker.TupleTests.run files target)
    unless results == List.replicate (22 + 9 + 3 + 45 + 50) true do
      throw (IO.userError s!"unexpected comparison results for {repr target}: {repr results}")
  IO.println "22 Bool assertions, 9 ordering assertions, 3 genericCompare, 45 direct and 50 overloaded tuple probes passed for HOL and Isabelle."
