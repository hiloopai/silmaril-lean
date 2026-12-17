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

@[simp] theorem bind_pure (x : UndefSet α) :
    UndefSet.bind x (fun a => .defined {a}) = x := by
  cases x with
  | undef => rfl
  | defined S =>
    simp only [Silmaril.UndefSet.bind]
    split
    · simp at ‹∃ a ∈ S, UndefSet.defined {a} = UndefSet.undef›
    · congr 1
      ext b
      simp

theorem bind_assoc (s : UndefSet α) (f : α → UndefSet β) (g : β → UndefSet γ) :
    UndefSet.bind (UndefSet.bind s f) g =
      UndefSet.bind s (fun a => UndefSet.bind (f a) g) := by
  classical
  cases s with
  | undef => rfl
  | defined S =>
    let lhs := UndefSet.bind (UndefSet.bind (.defined S) f) g
    let rhs := UndefSet.bind (.defined S) (fun a => UndefSet.bind (f a) g)
    have ht : lhs = .undef ↔ rhs = .undef := by
      constructor
      · intro hl
        rcases (bind_eq_undef_iff _ g).1 hl with hi | ⟨b, hb, hgb⟩
        · rcases (bind_defined_eq_undef_iff S f).1 hi with ⟨a, ha, hfa⟩
          exact (bind_defined_eq_undef_iff S _).2 ⟨a, ha,
            (bind_eq_undef_iff (f a) g).2 (.inl hfa)⟩
        · have hi : UndefSet.bind (.defined S) f ≠ .undef := by
            intro hi
            rw [hi] at hb
            simp at hb
          rcases (mem_values_bind f hi b).1 hb with ⟨a, ha, hab⟩
          exact (bind_defined_eq_undef_iff S _).2 ⟨a, ha,
            (bind_eq_undef_iff (f a) g).2 <| .inr ⟨b, hab, hgb⟩⟩
      · intro hr
        rcases (bind_defined_eq_undef_iff S _).1 hr with ⟨a, ha, ha'⟩
        rcases (bind_eq_undef_iff (f a) g).1 ha' with hfa | ⟨b, hb, hgb⟩
        · have hi : UndefSet.bind (.defined S) f = .undef :=
            (bind_defined_eq_undef_iff S f).2 ⟨a, ha, hfa⟩
          exact (bind_eq_undef_iff _ g).2 (.inl hi)
        · by_cases hi : lhs = .undef
          · exact hi
          · apply (bind_eq_undef_iff _ g).2
            right
            exact ⟨b, (mem_values_bind f (by
              intro h
              exact hi ((bind_eq_undef_iff _ g).2 (.inl h))) b).2 ⟨a, ha, hb⟩, hgb⟩
    apply eq_of_undef_iff_of_values_eq ht
    by_cases hl : lhs = .undef
    · have hr : rhs = .undef := ht.mp hl
      simp [lhs, rhs, hl, hr]
    · have hr : rhs ≠ .undef := fun h => hl (ht.mpr h)
      have hi : UndefSet.bind (.defined S) f ≠ .undef := by
        intro h
        exact hl ((bind_eq_undef_iff _ g).2 (.inl h))
      apply Set.ext
      intro c
      constructor
      · intro hc
        rcases (mem_values_bind g hl c).1 hc with ⟨b, hb, hbc⟩
        rcases (mem_values_bind f hi b).1 hb with ⟨a, ha, hab⟩
        have hfa : UndefSet.bind (f a) g ≠ .undef := by
          intro h
          exact hr ((bind_defined_eq_undef_iff S _).2 ⟨a, ha, h⟩)
        exact (mem_values_bind (fun a => UndefSet.bind (f a) g) hr c).2
          ⟨a, ha, (mem_values_bind g hfa c).2 ⟨b, hab, hbc⟩⟩
      · intro hc
        rcases (mem_values_bind (fun a => UndefSet.bind (f a) g) hr c).1 hc with
          ⟨a, ha, hac⟩
        have hfa : UndefSet.bind (f a) g ≠ .undef := by
          intro h
          exact hr ((bind_defined_eq_undef_iff S _).2 ⟨a, ha, h⟩)
        rcases (mem_values_bind g hfa c).1 hac with ⟨b, hab, hbc⟩
        exact (mem_values_bind g hl c).2 ⟨b,
          (mem_values_bind f hi b).2 ⟨a, ha, hab⟩, hbc⟩

theorem lawfulMonad : LawfulMonad UndefSet :=
  LawfulMonad.mk' (m := UndefSet)
    (id_map := by
      intro α x
      cases x with
      | defined s =>
        simp only [Functor.map, Silmaril.UndefSet.bind]
        split
        · simp at ‹∃ a ∈ s, UndefSet.defined {a} = UndefSet.undef›
        · congr 1
          ext b
          simp
      | undef => rfl)
    (pure_bind := pure_bind) (bind_assoc := bind_assoc)

end UndefSet

end Silmaril.Proofs.Prelude.ChoiceMonad.Concrete
