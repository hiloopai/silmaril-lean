module

public import Silmaril.Logic.Lem.Library.Structural.Printers

/-! # Unique description from Function_extra.lem

The specification uses mathematical equality. Predicates can range over
infinite carriers, including function spaces.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Description
open Core

variable {α : Type}

open Classical in
/-- Isabelle's The_opt returns Nothing on both zero and multiple solutions. -/
noncomputable def unique (p : α → Bool) : Option α :=
  if h : ∃! x, p x = true then some h.choose else none

theorem none_iff (p : α → Bool) : unique p = none ↔ ¬ ∃! x, p x = true := by
  unfold unique; split <;> simp_all

theorem some_iff (p : α → Bool) (x : α) :
    unique p = some x ↔ p x = true ∧ ∀ y, p y = true → x = y := by
  unfold unique; split
  · rename_i h; rw [Option.some.injEq]; exact ⟨fun e => e ▸ ⟨h.choose_spec.1, fun y hy => (h.choose_spec.2 y hy).symm⟩,
      fun hx => (h.choose_spec.2 x hx.1).symm⟩
  · rename_i h; exact iff_of_false (by simp) (fun hx => h ⟨x, hx.1, fun y hy => (hx.2 y hy).symm⟩)

/-- A logical linker can carry full-space choice without evaluating a
predicate. Certificates cover arbitrary carriers, including functions. -/
abbrev Operator := {op : (α : Type) → (α → Bool) → Option α // op = @unique}

noncomputable def full : Operator := ⟨@unique, rfl⟩

theorem Operator.eq_full (op : Operator) : op = full := Subtype.ext op.property

theorem Operator.some_iff (op : Operator) (p : α → Bool) (x : α) :
    op.val α p = some x ↔ p x = true ∧ ∀ y, p y = true → x = y := by
  rw [op.property]; exact Description.some_iff p x

theorem Operator.none_iff (op : Operator) (p : α → Bool) :
    op.val α p = none ↔ ¬ ∃! x, p x = true := by
  rw [op.property]; exact Description.none_iff p

variable {old : List TypeCtor} {D : TypeModel} (h : (Maybe.group old).Realizes D) (δ : TyEnv 1)

/-- The exact source scheme, with the result in the allocated variant. -/
noncomputable def meaning : @Val _ D δ descriptionScheme.body :=
  fun p => Maybe.pack h (fun _ => δ 0) (unique p)

theorem spec (p : (δ 0).carrier → Bool) (x : (δ 0).carrier) :
    meaning h δ p = Maybe.pack h (fun _ => δ 0) (some x) ↔
      p x = true ∧ ∀ y, p y = true → x = y :=
  ((Maybe.view h (fun _ => δ 0)).symm.injective.eq_iff).trans (some_iff p x)

theorem missing (p : (δ 0).carrier → Bool) :
    meaning h δ p = Maybe.pack h (fun _ => δ 0) none ↔ ¬ ∃! x, p x = true :=
  ((Maybe.view h (fun _ => δ 0)).symm.injective.eq_iff).trans (none_iff p)

end Silmaril.Logic.Lem.Library.Structural.Description
