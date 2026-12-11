module

public import Mathlib.Order.Interval.Set.Basic

/-! # Domains and profiles of partial recognizers

Use canonical outputs for equality. To compare richer outputs up to an
equivalence, project to an observation or to the quotient by that equivalence.
The domain may include consistency of the input and any admission hypotheses.
There is no promise of success on the domain or of rejection outside it.
-/

@[expose] public section
namespace Silmaril.Recognizer

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

def FunctionalOn (D : α → Prop) (R : α → β → Prop) : Prop :=
  ∀ ⦃x y z⦄, D x → R x y → R x z → y = z

def graph (p : α → Option β) (x : α) (y : β) : Prop := p x = some y

def restrict (D : α → Prop) (R : α → β → Prop) (x : α) (y : β) : Prop :=
  D x ∧ R x y

def SoundOn (D : α → Prop) (R : α → β → Prop) (p : α → Option β) : Prop :=
  ∀ ⦃x y⦄, D x → graph p x y → R x y

def CompleteOn (D : α → Prop) (R : α → β → Prop) (p : α → Option β) : Prop :=
  ∀ ⦃x y⦄, D x → R x y → graph p x y

/-- Pointwise inclusion under one envelope. Functionality is inherited on the
domain where the envelope is functional. The top profile is the envelope itself. -/
abbrev Profile (E : α → β → Prop) := ↥(Set.Iic E)

/-- Forget output details. The projected relation retains an existential witness. -/
def project (f : β → γ) (R : α → β → Prop) (x : α) (z : γ) : Prop :=
  ∃ y, R x y ∧ f y = z

/-- Reindex by an input observation. This cannot observe any other input fields. -/
def pull (g : γ → α) (R : α → β → Prop) (a : γ) (y : β) : Prop := R (g a) y

namespace Profile

variable {E F : α → β → Prop}

/-- Widen the envelope without changing a single related pair. -/
def cast (h : E ≤ F) (P : Profile E) : Profile F :=
  ⟨P.val, fun x y r => h x y (P.property x y r)⟩

def restrict (D : α → Prop) (P : Profile E) : Profile E :=
  ⟨Recognizer.restrict D P.val, fun x y h => P.property x y h.2⟩

def project (f : β → γ) (P : Profile E) : Profile (Recognizer.project f E) :=
  ⟨Recognizer.project f P.val, fun x _ ⟨y, h, he⟩ => ⟨y, P.property x y h, he⟩⟩

def pull (g : γ → α) (P : Profile E) : Profile (Recognizer.pull g E) :=
  ⟨Recognizer.pull g P.val, fun a y h => P.property (g a) y h⟩

end Profile
end Silmaril.Recognizer
