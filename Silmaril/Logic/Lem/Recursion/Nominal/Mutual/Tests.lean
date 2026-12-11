module

import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Linked
import Silmaril.Logic.Lem.Library.Lists.Mapping.Tests
meta import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Linked
meta import Silmaril.Logic.Lem.Library.Lists.Mapping.Tests

/-! # Two traversals of the same imported syntax, in reverse group order -/

namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Tests
open Elaboration
private def syntaxFile := "
type expr = Const of bool | Apply of expr * expr | Let of decl | Fields of list (bool * expr)
and decl = Body of expr | Many of list decl
let helper (x:bool) = [x;x]"

private def functions := "open import List Syntax
let rec names_decl (d:decl) : list bool = match d with
| Body e -> names e
| Many ds -> List.concat (List.map names_decl ds)
end
and names (e:expr) : list bool = match e with
| Const b -> helper b
| Apply x y -> names x ++ names y
| Let d -> names_decl d
| Fields xs -> List.concat (List.map (fun (k,y) -> names y) xs)
end
let rec set_decl (flag : bool) (d:decl) : decl = match d with
| Body e -> Body (fill flag e)
| Many ds -> Many (List.map (fun x -> set_decl flag x) ds)
end
and fill (flag : bool) (e:expr) : expr = match e with
| Const b -> Const flag
| Apply x y -> Apply (fill flag x) (fill flag y)
| Let d -> Let (set_decl flag d)
| Fields xs -> Fields (List.map (fun (k,y) -> (k, fill flag y)) xs)
end"

private def client := "open import Syntax Check
let input = Let (Many [Body (Apply (Const true) (Fields [(false, Const false)]))])
let first = names input
let second = names (fill true input)
let marks = match fill true (Fields [(false, Const false)]) with
| Fields [(k, Const b)] -> [k;b]
| _ -> []
end"

private def sources : Sources := [
  ("num.lem", Library.Lists.Mapping.Tests.numbers),
  ("list.lem", "open import Num\n" ++ Library.Lists.Mapping.Tests.source),
  ("syntax.lem", syntaxFile), ("check.lem", functions), ("client.lem", client)]

private def run (t : Surface.Target) (ss : Sources) : Check (List (List Bool)) :=
  (parseSources ss).bind fun fs => (Standard.prepare t fs).bind fun q =>
    (linkFilesWith _ _ (adapter q).hooks fs).bind fun dev => do
      for label in ["names_decl", "names", "fill", "set_decl"] do
        unless (site? dev ["Check", label]).isSome do reject default ("missing " ++ label)
      let _ := dev.world.types
      ["first","second","marks"].mapM fun label => do
        let v ← dev.exported ⟨⟨default, "Client"⟩, [⟨default, label⟩]⟩ (.list .bool)
        return v.term.value dev.world.runtime Fin.elim0

private def edit (before after : String) : Sources :=
  sources.map fun (k, s) => (k, s.replace before after)

private def accepts (ss : Sources) (first second marks : List Bool) : Bool :=
  [Surface.Target.hol, .isabelle].all fun t => (run t ss).toOption == some [first, second, marks]

/-- Remove the client. The error must be at the defining site. -/
private def rejects (before after : String) : Bool :=
  [Surface.Target.hol, .isabelle].all fun t =>
    match run t ((edit before after).dropLast) with
    | .error e => e.span.start.file == "check.lem"
    | .ok _ => false

#guard accepts sources [true,true,false,false] [true,true,true,true] [false,true]
#guard accepts (edit "List.map" "map") [true,true,false,false] [true,true,true,true] [false,true]
#guard accepts (edit "Apply (fill flag x)" "Apply (fill false x)") [true,true,false,false] [false,false,true,true] [false,true]
#guard accepts (edit "[x;x]" "[x]") [true,false] [true,true] [false,true]

#guard accepts (edit "let concat = foldr append []" "let concat xs = []") [] [] [false,true]
#guard rejects "count_map f l 0" "[]"
#guard rejects "names x ++ names y" "names x ++ names e"
#guard rejects "names x ++ names y" "names_decl x ++ names y"
#guard rejects "names x ++ names y" "names (Apply x y)"
#guard rejects "fill flag x" "fill (fill flag x) x"
#guard rejects "fill flag x" "fill x x"
#guard rejects "fun (k,y) -> names y" "fun (k,y) -> names k"
#guard rejects "(k, fill flag y)" "(flag, fill flag y)"
#guard rejects "fun x -> set_decl flag x" "fun flag -> set_decl flag flag"
#guard rejects "| Const b -> helper b" "| Let b -> helper b"
#guard rejects "| Const b -> helper b" ""
#guard rejects "and fill (flag : bool)" "and fill (flag : expr)"

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Tests
