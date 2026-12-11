module

import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Kernel check at a fixed word type, with logical predicates left abstract -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains

open Lem
open scoped Lem.Shallow

private def files := lem_files% [
  "basic_classes.lem" => "val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool

declare hol      target_rep function unsafe_structural_equality = infix `=`",
  "num.lem" => "type int64
declare hol      target_rep type int64 = `word64`",
  "domains.lem" => "open import Basic_classes Num
let equalLong (x : int64) (y : int64) = unsafe_structural_equality x y"]

private def texts {ss} (_ : Shallow.Parsed ss) := ss
variable (q : (D : Core.TypeModel) → Lem.Standard.Predicates D)

private def linked : Lem.Standard.Linked .hol (texts files) :=
  let b := (Lem.Standard.linkFiles .hol files.val (some q)).toOption.get (by lem_rfl)
  ⟨b.1, files.val, files.property, b.2⟩

attribute [local irreducible] linked

private abbrev long := Op.word .w64

/-- Nominal types with empty argument vectors can be propositionally
equal even when their argument functions do not reduce to the same term. -/
private def operand? {ss} (d : Lem.Standard.Linked .hol ss) : Option (Core.Ty 0) := do
  let s ← d.development.world.lookup (source long)
  match s.1 with
  | ⟨0, .arr a _⟩ => some a
  | _ => none

private def operand := (operand? (linked q)).get (by lem_rfl)

private theorem accepted :
    (Comparator.check (linked q) Word.Width.w64.ty (source long) (name long) false false).isSome := by
  have h : operand q = Word.Width.w64.ty := of_decide_eq_true (by lem_rfl)
  rw [← h]
  lem_rfl

example : (linked q).development.files.jobs.any Word.Width.w64.printer := by lem_rfl
example : (linked q).development.files.jobs.any Word.Width.w32.printer = false := by lem_rfl
example : (Comparator.check (linked q) Word.Width.w32.ty (source long) (name long) false false).isNone := by lem_rfl

private def comparison : checked (linked q) long :=
  (Comparator.check (linked q) Word.Width.w64.ty (source long) (name long) false false).get (accepted q)

example {O} (H : Families O) (x y : Value (Word.families H) (Word.wordTy O 6)) :
    (comparison q).via Fin.elim0 (Word.encode H (linked q) Fin.elim0 .w64) x y = true ↔ x = y :=
  ((comparison q).law Fin.elim0 _ _).trans (Word.encode H (linked q) Fin.elim0 .w64).symm.injective.eq_iff

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains
