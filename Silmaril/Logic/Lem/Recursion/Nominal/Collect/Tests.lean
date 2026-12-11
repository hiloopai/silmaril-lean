module

import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Linked
import Silmaril.Logic.Lem.Library.Lists.Mapping.Tests
meta import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Linked
meta import Silmaril.Logic.Lem.Library.Lists.Mapping.Tests

/-! # Ordered, repeated, omitted and labeled recursive children -/

namespace Silmaril.Logic.Lem.Recursion.Nominal.Collect.Tests
open Elaboration Library.Lists.Mapping.Tests

private def shape := "type tree =
  | Empty | Bind of bool | As of tree * bool | Alt of tree * tree
  | Items of list tree | Labels of list (bool * tree) | Both of tree * tree"

private def program := "open import List Shape
let rec names (parent : tree) : list bool =
match parent with
 | Empty -> []
 | Bind b -> [b]
 | As t b -> (names t) ++ [b]
 | Alt l r -> (names l)
 | Items ts -> (List.concat (List.map names ts))
 | Labels pairs -> (List.concat (List.map names (List.map (fun (label,p) -> p) pairs)))
 | Both l r -> (names l) ++ (names r)
end"

private def client := "open import Shape Visitor
let xs = Items [As (Bind false) true; Alt (Bind true) (Bind false); Empty]
let ys = Labels [(false, Bind true); (true, Bind false)]
let answer = names (Both xs ys)"

private def run (t : Surface.Target) (prog : String) (lib := source) : Check (Bool × List Bool) :=
  (parseSources (files lib ++ [("shape.lem", shape), ("visitor.lem", prog), ("client.lem", client)])).bind fun fs =>
  (Standard.prepare t fs).bind fun q =>
  (linkFilesWith _ _ (adapter q).hooks fs).bind fun dev => do
  let inc := Component.left (a := rules q.groups t) (b := q.rules) rfl
  let _ := dev.world.types
  let result ← dev.exported ⟨⟨default, "Client"⟩, [⟨default, "answer"⟩]⟩ (.list .bool)
  return ((check? inc dev ["Visitor", "names"]).isSome, result.term.value dev.world.runtime Fin.elim0)

private def accepts (prog : String) (xs : List Bool) :=
  [Surface.Target.hol, .isabelle].all fun t => (run t prog).toOption == some (true, xs)

private def rejects (prog : String) (lib := source) (cert := false) :=
  [Surface.Target.hol, .isabelle].all fun t =>
    match run t prog lib with
    | .ok _ => false
    | .error e => e.span.start.file == "visitor.lem" &&
        (!cert || e.message == "cannot certify List.map, concat and append")

#guard accepts program [false,true,true,true,false]
#guard accepts (program.replace "map names ts" "map (fun x -> names x) ts") [false,true,true,true,false]
#guard accepts (program.replace "(names l) ++ (names r)" "(names r) ++ (names r)") [true,false,true,false]
#guard accepts ((program.replace "List.map" "map").replace "List.concat" "concat") [false,true,true,true,false]

-- Types are unchanged. Each edited library must link up to the recursive declaration.
#guard rejects program (source.replace "count_map f l 0" "[]") true
#guard rejects program (source.replace "let concat = foldr append []" "let concat xs = []") true
#guard rejects program (source.replace "x :: (xs' ++ ys)" "xs' ++ ys") true

-- Keep the function and constructor names. These sites have no such structural interpretation.
#guard rejects (program.replace "names t)" "names parent)")
#guard rejects (program.replace "map names ts" "map (fun x -> names parent) ts")
#guard rejects (program.replace "map names ts" "map (fun names -> names names) ts")
#guard rejects (program.replace "-> p) pairs" "-> label) pairs")
#guard rejects (program.replace "Alt l r" "Alt l l")
#guard rejects (program.replace "Alt l r" "Both l r")
#guard rejects (program.replace "| Empty -> []" "")
#guard rejects (program.replace "parent" "List")
#guard rejects (program.replace "Bind b -> [b]" "Bind b -> [parent]")

end Silmaril.Logic.Lem.Recursion.Nominal.Collect.Tests
