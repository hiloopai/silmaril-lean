module

public import Silmaril.Prelude.ChoiceMonad.Concrete.UndefSet

@[expose] public section

namespace Silmaril.Proofs.Prelude.ChoiceMonad.Concrete

universe u

open Set
open Silmaril

namespace UndefSet

variable {α β γ : Type u}

@[simp] theorem values_defined (s : Set α) :
    UndefSet.values (.defined s) = s := rfl

@[simp] theorem values_undef :
    UndefSet.values (.undef : UndefSet α) = ∅ := rfl

@[simp] theorem bind_undef (f : α → UndefSet β) :
    UndefSet.bind .undef f = .undef := rfl

@[simp] theorem bind_defined_empty (f : α → UndefSet β) :
    UndefSet.bind (.defined (∅ : Set α)) f = .defined ∅ := by
  simp [Silmaril.UndefSet.bind]

@[simp] theorem bind_defined_eq_undef_iff (s : Set α) (f : α → UndefSet β) :
    UndefSet.bind (.defined s) f = .undef ↔ ∃ a ∈ s, f a = .undef := by
  simp [Silmaril.UndefSet.bind]

theorem bind_eq_undef_iff (x : UndefSet α) (f : α → UndefSet β) :
    UndefSet.bind x f = .undef ↔
      x = .undef ∨ ∃ a ∈ UndefSet.values x, f a = .undef := by
  cases x with
  | undef => simp [Silmaril.UndefSet.bind]
  | defined s => simp [Silmaril.UndefSet.bind]

theorem bind_defined_mem_defined (s : Set α) (f : α → UndefSet β)
    (hf : ¬ ∃ a ∈ s, f a = .undef) (b : β) :
    b ∈ UndefSet.values (UndefSet.bind (.defined s) f) ↔
      ∃ a ∈ s, b ∈ UndefSet.values (f a) := by
    simp [Silmaril.UndefSet.bind, hf]

theorem mem_values_bind {x : UndefSet α} (f : α → UndefSet β)
    (h : UndefSet.bind x f ≠ .undef) (b : β) :
    b ∈ UndefSet.values (UndefSet.bind x f) ↔
      ∃ a ∈ UndefSet.values x, b ∈ UndefSet.values (f a) := by
  cases x with
  | undef => exact (h rfl).elim
  | defined s =>
    apply bind_defined_mem_defined
    intro hf
    exact h ((bind_defined_eq_undef_iff s f).2 hf)

theorem eq_of_undef_iff_of_values_eq {x y : UndefSet α}
    (ht : (x = .undef ↔ y = .undef))
    (hv : UndefSet.values x = UndefSet.values y) : x = y := by
  cases x <;> cases y <;> simp_all [Silmaril.UndefSet.values]

@[simp] theorem pure_bind (a : α) (f : α → UndefSet β) :
    UndefSet.bind (.defined {a}) f = f a := by
  cases h : f a with
  | undef => simp [Silmaril.UndefSet.bind, h]
  | defined t =>
    simp [Silmaril.UndefSet.bind, h]

end UndefSet

end Silmaril.Proofs.Prelude.ChoiceMonad.Concrete
