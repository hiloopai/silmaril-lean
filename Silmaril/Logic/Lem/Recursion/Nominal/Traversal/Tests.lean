module

import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Input
import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Linked
meta import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Input
meta import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Linked

/-! # Source clients and rejection tests under both targets -/

namespace Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Tests
open Elaboration

private def sources : Sources := Cmm.inputs.val.map fun f => (f.filename, f.source)
private def edit (ss : Sources) (before after : String) : Sources :=
  ss.map fun (f, text) => (f, text.replace before after)

private def run (ss : Sources) (t : Surface.Target) : Check (List Bool) :=
  (parseSources ss).bind fun fs =>
  (Standard.prepare t fs).bind fun p =>
  (linkFilesWith _ _ (adapter p).hooks fs).map fun b => b.claims.map (·.run)

private def accepts (ss : Sources) (results : List Bool) :=
  [Surface.Target.hol, .isabelle].all fun t => (run ss t).toOption == some results

private def rejects (ss : Sources) (cert : Bool := false) :=
  [Surface.Target.hol, .isabelle].all fun t =>
    match run ss t with
    | .ok _ => false
    | .error e => e.span.start.file == "cmm.lem" &&
        (!cert || e.message == "cannot certify the scoped List.all traversal")

private def client := "open import Cmm
let nested (b:bool) = apply_tree (Node [(\"empty\", Node []); (\"id\", Node [(\"child\", Leaf (fun y -> y))])]) b
assert empty : apply_tree (Node []) false
assert holds : nested true
assert fails : nested false"

private def batch := edit sources "(pre_execution * execution_witness * relation_list)" "bool" ++ [("client.lem", client)]

#guard accepts batch [true, true, false]
#guard accepts (edit batch "List.all (" "all (") [true, true, false]
-- Without the printer directives the saved body calls the closed conjunction.
#guard accepts (batch.map fun (k, text) =>
  (k, if k == "bool.lem" then (text.splitOn "declare hol").head! else text)) [true, true, false]

private def probe := "open import Cmm
let x = Node [(\"test\", Leaf (fun e -> match e with (_,_,xs) -> match xs with [] -> true | _ -> false end end))]
assert passes : apply_tree x (Pre true, Witness true, [])
assert fails : apply_tree x (Pre true, Witness true, [false])"

-- Small inhabitants for the two records. Spell out the leaf domain so
-- this test checks publication independently of abbreviation expansion.
private def triple : Sources :=
  let suffix := (sources.getLast!.2.splitOn "type named_predicate_tree =").getLast!
  let cmm := "open import List
type pre_execution = Pre of bool
type execution_witness = Witness of bool
type named_predicate_tree =" ++ suffix.replace "complete_execution" "(pre_execution * execution_witness * list bool)"
  sources.dropLast ++ [("cmm.lem", cmm), ("client.lem", probe)]

#guard accepts triple [true, false]
#guard [Surface.Target.hol, .isabelle].all fun t =>
  match run (edit triple "(Pre true, Witness true, [])" "(Pre true, (Witness true, []))") t with
  | .error e => e.span.start.file == "client.lem" && e.span.start.line == 3 &&
      e.message == "conflicting source tuple grouping"
  | .ok _ => false

-- Keep the names, types and printers. The *earlier* files must link and
-- the recursive site itself must refuse the changed meanings.
#guard rejects (edit sources "P e && r" "r") true
#guard rejects (edit sources "foldl f (f b x) xs" "foldl f b xs") true

-- Standard checks the upstream Boolean truth table before reaching Cmm.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  match run (edit sources "(true, true) -> true" "(true, true) -> false") t with
  | .error e => e.span.start.file == "bool.lem" && e.message == "incomplete or incorrect Bool truth table"
  | .ok _ => false

#guard rejects (edit sources "apply_tree branch X" "apply_tree pred_tree X")
#guard rejects (edit sources "apply_tree branch X" "apply_tree name X")
#guard rejects (edit sources "apply_tree branch X" "apply_tree branch branch")
#guard rejects (edit sources "name, branch" "X, branch")
#guard rejects (edit sources "name, branch" "apply_tree, branch")
#guard rejects (edit sources "pred_tree" "List")
#guard rejects (edit sources "| Node l -> List.all" "| Leaf l -> List.all")
#guard rejects (edit sources "  | Node of" "  | Extra\n  | Node of")
#guard rejects (edit (edit sources "List.all (" "all (") "let rec apply_tree" "let all p xs = false\nlet rec apply_tree")

/-- Original callback expressions of caml_typedef.lem:454,457.
Only test the shared arm checker here, without installing the rest of
the expression datatype or authorizing its other clauses. -/
private def visits (paired : Bool) (xs rhs : String) : Bool := Id.run do
  let .ok f := Surface.parseFileNamed "test.lem" ("let demo = " ++ rhs) | return false
  let [⟨_, .value (.plain _ b)⟩] := f.decls | return false
  let ns := Namespace.mk [] [] [("List", .mk ["List"] [("all", All.key)] [])]
  return (visit? ns paired "is_value_of_expr" xs [] ["e5"] (Ranked.Accumulator.grouped b.body.val)).isSome

#guard visits false "expr_list" "( (List.all (fun expr_ -> (is_value_of_expr expr_)) expr_list))"
#guard visits true "fieldl_expr_list" "( (List.all (fun (fieldl_,expr_) -> (is_value_of_expr expr_)) fieldl_expr_list))"

end Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Tests
