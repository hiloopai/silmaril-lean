module

import all Silmaril.Logic.Lem.Datatype.Nested.Mutual.Example
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Nesting, lexical scope and order of independent substitutions -/

namespace Silmaril.Logic.Lem.Datatype.Nested.Mutual.Tests
open Shallow
set_option maxRecDepth 80000

private def decls {ss} (p : Parsed ss) := (p.val.flatMap Source.typeGroups).head?.getD []

private def check {ss} (p : Parsed ss) := elaborate ["Pair"] .initial (decls p)

private def binary := lem_files% ["pair.lem" =>
  "type upper 'a 'b = U of 'a | Across of lower (upper 'b 'a) 'a
   and lower 'a 'b = L of 'a | Back of upper (lower 'b 'a) 'a"]

private def swapped := lem_files% ["pair.lem" =>
  "type upper 'a 'b = U of 'a | Across of lower (upper 'a 'b) 'a
   and lower 'a 'b = L of 'a | Back of upper (lower 'b 'a) 'a"]

private def collapsed := lem_files% ["pair.lem" =>
  "type upper 'a 'b = U of 'a | Across of lower (upper 'b 'b) 'a
   and lower 'a 'b = L of 'a | Back of upper (lower 'b 'a) 'a"]

private def plan := prepare (success (check binary) (by lem_rfl)).val .unit

private def links {ss} (p : Positive.Branching.Prepared nested) (hol : Bool) (x : Parsed ss) :=
  (Elaboration.linkFilesWith _ _ (p.withPatterns (Example.target hol)).hooks x.val).toOption.isSome

-- Both substitutions are well-formed alone. Neither authorizes reuse
-- of the original schema, even though the outer recipes coincide.
private theorem swap_forms : (check swapped).toOption.isSome := by lem_rfl
private theorem collapse_forms : (check collapsed).toOption.isSome := by lem_rfl
private theorem original_links (hol : Bool) : links plan hol binary := by cases hol <;> lem_rfl
private theorem swap_rejected (hol : Bool) : links plan hol swapped = false := by cases hol <;> lem_rfl
private theorem collapse_rejected (hol : Bool) : links plan hol collapsed = false := by cases hol <;> lem_rfl

private def elsewhere := lem_files% ["other.lem" =>
  "type upper 'a = U of 'a | Across of lower (upper 'a)
   and lower 'a = L of 'a | Back of upper (lower 'a)"]

private theorem outside (hol : Bool) : links Example.plan hol elsewhere = false := by cases hol <;> lem_rfl

private def wrong := lem_files% ["pair.lem" =>
  "type upper 'a = U of 'a | Across of lower (upper 'a)
   and lower 'a = L of 'a | Back of upper (lower 'a)
   let tip : upper bool = Across (L true)"]

private theorem mistyped (hol : Bool) : links Example.plan hol wrong = false := by cases hol <;> lem_rfl

private theorem negative : (check (lem_files% ["pair.lem" =>
  "type t 'a = End | Step of u (t 'a -> bool) and u 'b = Wrap of 'b"])).toOption.isNone := by lem_rfl

private theorem missingBase : (check (lem_files% ["pair.lem" =>
  "type t 'a = Step of u (t 'a) and u 'b = Wrap of 'b"])).toOption.isNone := by lem_rfl

private theorem ordinary : (check (lem_files% ["pair.lem" =>
  "type t 'a = End | Step of u 'a and u 'b = Wrap of 'b"])).toOption.isNone := by lem_rfl

private theorem singleton : (check (lem_files% ["pair.lem" =>
  "type t 'a = End | Step of t (t 'a)"])).toOption.isNone := by lem_rfl

-- Expansion discards the second argument of the abbreviation.
private theorem alias_forms : (check (lem_files% ["pair.lem" =>
  "type first 'a 'b = 'a
   and t 'a = End | Step of u (first (t 'a) bool)
   and u 'b = Wrap of 'b"])).toOption.isSome := by lem_rfl

run_elab do
  for name in [``Tree.substEquiv, ``agrees, ``realizes, ``rebase_eq, ``make_iff, ``induction_iff,
      ``prepare, ``installed, ``linked_iff, ``runtime_make, ``Example.declared, ``Example.induction, ``Example.whole] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Datatype.Nested.Mutual.Tests
