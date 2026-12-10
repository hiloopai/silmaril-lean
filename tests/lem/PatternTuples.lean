module

import Silmaril.Logic.Lem.Pattern.Linker.TupleTests
meta import Silmaril.Logic.Lem.Pattern.Linker.TupleTests

/-! Replay the whole pinned Bool file and the ordering predicates and
unconstrained tuple comparisons from Basic_classes. See patterns.sh. -/

open Silmaril.Logic.Lem

private def nested (sep : String) : List String → String
  | [] => "()"
  | [x] => x
  | x :: rest => "(" ++ x ++ sep ++ nested sep rest ++ ")"

/-- Spell the two product types in each higher-arity signature as binary
products. Keep the parameter patterns and the entire RHS unchanged. -/
private def signatures (src : String) : String :=
  [3, 4, 5, 6].foldl (fun text n =>
    let vars := ["'a", "'b", "'c", "'d", "'e", "'f"].take n
    text.replace ("(" ++ String.intercalate " * " vars ++ ")") (nested " * " vars)) src

private def comparisons (lines : List String) : String :=
  let ranges := [(5, 5), (86, 86), (103, 111), (119, 129), (280, 285),
    (328, 334), (366, 368), (399, 402), (433, 436), (467, 471)]
  signatures <| String.intercalate "\n" (ranges.flatMap fun (first, last) =>
    (lines.drop (first - 1)).take (last - first + 1))

private def tuple (xs : List String) : String :=
  nested ", " xs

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

private def client : String :=
  let names := ["pair", "triple", "quadruple", "quintuple", "sextuple"]
  let rows := names.zipIdx.flatMap fun (name, i) => probes name (i + 2)
  "open import Basic_classes\n" ++ String.intercalate "\n"
    (rows.zipIdx.map fun (e, i) => s!"assert cmp{i} : {e}")

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected the pinned Lem library directory")
  let bool ← IO.FS.readFile (dir ++ "/bool.lem")
  let basic ← IO.FS.readFile (dir ++ "/basic_classes.lem")
  let files := [("bool.lem", bool), ("basic_classes.lem", comparisons (basic.splitOn "\n")),
    ("use.lem", client)]
  for target in [Surface.Target.hol, .isabelle] do
    let results ← IO.ofExcept (Pattern.Linker.TupleTests.run files target)
    unless results == List.replicate (22 + 9 + 45) true do
      throw (IO.userError s!"unexpected comparison results for {repr target}: {repr results}")
  IO.println "22 Bool assertions, 9 ordering assertions and 45 tuple probes passed for HOL and Isabelle."
