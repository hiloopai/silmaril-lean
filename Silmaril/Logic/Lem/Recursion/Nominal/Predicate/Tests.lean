module

import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Linked
import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Input
meta import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Linked
meta import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Input

/-! # A typed import, structural calls and rejected lookalikes -/

namespace Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Tests
open Elaboration

private def client := "open import Syntax Check
let bad = Block (Decl Op)
let deep = Many [Named [(false, Apply Op Atom)]; Many []]
let answers = [value deep; value (Apply Atom Atom); value (Apply Op bad); value (Named [(true, bad)])]"

private def batch := (Example.inputs.val.map fun f => (f.filename, f.source)) ++ [("client.lem", client)]

private def run (t : Surface.Target) (ss : Sources) : Check (List Bool) :=
  (parseSources ss).bind fun fs =>
  (Standard.prepare t fs).bind fun q =>
  (linkFilesWith _ _ (adapter q).hooks fs).bind fun dev => do
  let inc := Component.left (a := rules q.groups t) (b := q.rules) rfl
  let some u := check? inc dev ["Check","value"] | reject default "missing predicate equations"
  unless u.layout.program.subject.root.val == 1 do reject default "wrong family member"
  let _ := dev.world.types
  let result ← dev.exported ⟨⟨default, "Client"⟩, [⟨default, "answers"⟩]⟩ (.list .bool)
  return result.term.value dev.world.runtime Fin.elim0

private def edit (before after : String) : Sources :=
  batch.map fun (k, s) => (k, s.replace before after)

private def accepts (ss : Sources) (expected : List Bool) :=
  [Surface.Target.hol, .isabelle].all fun t => (run t ss).toOption == some expected

private def rejects (before after : String) (msg := "") :=
  [Surface.Target.hol, .isabelle].all fun t =>
    match run t (edit before after) with
    | .error e => e.span.start.file == "check.lem" && (msg.isEmpty || e.message == msg)
    | .ok _ => false

#guard accepts batch [true, false, false, false]
#guard accepts (edit "List.all" "all") [true, false, false, false]
#guard accepts (edit "Op -> true | _ -> false" "Op -> false | _ -> true") [false, true, false, false]
#guard accepts (edit "Syntax.operator f" "value f") [true, true, false, false]

#guard rejects "P e && r" "r" "cannot certify List.all and Bool.&&"
#guard rejects "operator (x : expr) : bool = match x with Op -> true | _ -> false end" "operator (x : bool) = x"
  "expected an earlier predicate at the declared field type"
#guard rejects "Block d -> false" "Block d -> value d"
#guard rejects "value x)" "value e)"
#guard rejects "fun y -> value y" "fun y -> value e"
#guard rejects "fun y -> value y" "fun value -> value value"
#guard rejects "fun (k,y) -> value y" "fun (k,y) -> value k"
#guard rejects "Apply f x" "Apply x x"
#guard rejects "Apply f x" "Apply Syntax x"
#guard rejects "| Op -> true" "| Atom -> true"
#guard rejects "| Op -> true" ""

end Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Tests
