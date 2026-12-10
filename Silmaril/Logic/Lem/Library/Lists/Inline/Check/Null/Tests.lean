module

import Silmaril.Logic.Lem.Library.Lists.Inline.Null.Thms
import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Null.Thms
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs

/-! # Check the exact parsed Isabelle null inline without invoking polymorphic equality -/

namespace Silmaril.Logic.Lem.Library.Lists.Inline.Null
open Core Elaboration
open ToIsabelle.Basic.Example (table)
open scoped Shallow

noncomputable section

private def parts := Component.left (D := table) (a := basic) (b := pattern) rfl
private def predicates := (Component.left (D := table) (a := logical) (b := classRules) rfl).trans parts
private def methods := (Component.right (D := table) (a := logical) (b := classRules) rfl).trans parts
private def pats := Component.right (D := table) (a := basic) (b := pattern) rfl

private def inputs (w : World) {D : TypeModel} (hd : w.types = D)
    (P : Pattern.Linker.Imports w.frame) (Q : @Sugar.Full D _ (w.runtimeAt hd)) :
    Check.NullImports w := by cases hd; exact ⟨P.tests, Q⟩

private def getDeps (w : World) (hr : w.rules = some (basic.union pattern rfl))
    (hd : w.types = table) : Check.NullImports w :=
  inputs w hd (Pattern.Linker.imports pats hr hd) (includeThrough (predicates.includes hr hd) full)

private def keys (w : World) (hr : w.rules = some (basic.union pattern rfl)) (ns : Namespace) :=
  let notes := (w.notesFor hr).filterMap methods.notes.get?
  (Classes.Adapter.inventory notes ns).context.factories.map Prod.fst

private def deps :=
  getDeps finalWorld linked.development.files.extension.rules_eq linked.development.files.extension.types_eq

private def factories := keys finalWorld linked.development.files.extension.rules_eq visible

private def check (ks : List Key) (b : Body finalWorld.frag sig.scheme) :=
  Check.nullAt finalWorld deps ks ["List", "null"] sig original.symbol found b

example : (check factories replacement.term).isSome = true := by lem_rfl
example : (check [] replacement.term).isSome = false := by lem_rfl

/-- Use the second method of the *same* factory. The right side is
well typed but now has the opposite truth condition. -/
private def different := lem_files% ["list.lem" => "let inline {isabelle} null l = (l <> [])"]
private def other : Surface.Expr :=
  ((different.val.head (by decide +kernel)).decls.findSome? fun d => match d.val with
    | .value (.inline ts b) => if selected .isabelle ts then (bindingRhs b).map Prod.snd else none
    | _ => none).get (by lem_rfl)

private def bad := (Shallow.success (checkRhs other) (by lem_rfl)).val

example : (check factories bad.term).isSome = false := by lem_rfl

end
end Silmaril.Logic.Lem.Library.Lists.Inline.Null
