module

public import Silmaril.Prelude.ChoiceMonad.Concrete.UndefSet
import Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.UndefSet

@[expose] public section

namespace Silmaril.UndefSet

universe u

variable {α β γ : Type u}

instance : LawfulMonad UndefSet :=
  Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.UndefSet.lawfulMonad

theorem bind_pure (x : UndefSet α) :
    UndefSet.bind x (fun a => .defined {a}) = x :=
  Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.UndefSet.bind_pure x

theorem pure_bind (a : α) (f : α → UndefSet β) :
    UndefSet.bind (.defined {a}) f = f a :=
  Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.UndefSet.pure_bind a f

theorem bind_assoc (s : UndefSet α) (f : α → UndefSet β) (g : β → UndefSet γ) :
    UndefSet.bind (UndefSet.bind s f) g =
      UndefSet.bind s (fun a => UndefSet.bind (f a) g) :=
  Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.UndefSet.bind_assoc s f g

@[simp] theorem bind_defined_empty (f : α → UndefSet β) :
    UndefSet.bind (.defined (∅ : Set α)) f = .defined ∅ :=
  Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.UndefSet.bind_defined_empty f

@[simp] theorem undef_ne_defined_empty :
    (.undef : UndefSet α) ≠ .defined ∅ := by
  simp

end Silmaril.UndefSet
