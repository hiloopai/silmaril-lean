module

import Silmaril.Logic.Lem.Library.Lists.Inline.Null.Thms
import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Null.Thms
import Silmaril.Logic.Lem.Directives.Linker.Hooks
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

private def agreement {r} (i : Component (basic.union pattern rfl) r table) (hints : Bool) :
    Directives.Linker.SiteVerifier r table :=
  fun w hr hd s =>
    let p := Pattern.Linker.imports (pats.trans i) hr hd
    let q := includeThrough ((predicates.trans i).includes hr hd) full
    let info := Classes.Adapter.inventory ((methods.trans i).readNotes hr) s.visible
    let keys := if hints then info.context.factories.map Prod.fst else []
    Check.nullAt w (.ofRuntime hd p.tests q) keys

private def check (hints : Bool) (b : Body finalWorld.frag sig.scheme) :=
  agreement (Component.refl _) hints finalWorld linked.development.files.extension.rules_eq
    linked.development.files.extension.types_eq {path := ["List"], visible}
    ["List", "null"] sig original.symbol found b

example : (check true replacement.term).isSome = true := by lem_rfl
example : (check false replacement.term).isSome = false := by lem_rfl

/-- Use the second method of the *same* factory. The right side is
well typed but now has the opposite truth condition. -/
private def different := lem_files% ["list.lem" => "let inline {isabelle} null l = (l <> [])"]
private def other : Surface.Expr :=
  ((different.val.head (by decide +kernel)).decls.findSome? fun d => match d.val with
    | .value (.inline ts b) => if selected .isabelle ts then (bindingRhs b).map Prod.snd else none
    | _ => none).get (by lem_rfl)

private def bad := (Shallow.success (checkRhs other) (by lem_rfl)).val

example : (check true bad.term).isSome = false := by lem_rfl

private def combined := (basic.union pattern rfl).union (Directives.Linker.rules .isabelle) rfl
private def sourcePart : Component (basic.union pattern rfl) combined table := by
  unfold combined
  apply Component.left
private def dirs : Component (Directives.Linker.rules .isabelle) combined table := by
  unfold combined
  apply Component.right

/-- Run the selected inline immediately after the definition, with the
equality overrides still handled by the class adapter. -/
private def nullFile := lem_files% ["list.lem" =>
"open import Bool Basic_classes
val null : forall 'a. list 'a -> bool
let null l = match l with [] -> true | _ -> false end
let inline {isabelle} null l = (l = [])"]

private def runSite :=
  let hooks := (adapter combined sourcePart).orElse (Directives.Linker.hooksAt dirs (agreement sourcePart true))
  let src := files.val.take 2 ++ nullFile.val
  (linkFilesWith combined table hooks src).map fun b =>
    b.files.extension.replaced.contains ["List", "null"]

example : runSite = .ok true := by lem_rfl

end
end Silmaril.Logic.Lem.Library.Lists.Inline.Null
