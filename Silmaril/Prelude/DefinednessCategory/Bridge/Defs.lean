module

public import Silmaril.Prelude.DefinednessCategory.Thms
public import Silmaril.Prelude.Definedness.Copy.Defs
public import Silmaril.Prelude.Definedness.Collapse.Defs

@[expose] public section

namespace Silmaril.Prelude.DefinednessCategory.Bridge

open Silmaril CategoryTheory

universe u v

/-- Restrict a definedness morphism to the defined strata. -/
def restrictDefined {α β : Type u} {P : α → Prop} {Q : β → Prop}
    (f : α → β) (hf : PreservesDefinedBy P Q f) :
    {a : α // P a} → {b : β // Q b} := fun a => ⟨f a.1, hf a.1 a.2⟩

/-- Restrict an undefinedness morphism to the undefined strata. -/
def restrictUndefined {α β : Type u} {P : α → Prop} {Q : β → Prop}
    (f : α → β) (hf : PreservesUndefinedBy P Q f) :
    {a : α // ¬ P a} → {b : β // ¬ Q b} := fun a => ⟨f a.1, hf a.1 a.2⟩

/-- The descent condition for a map into an undefined-collapse quotient. -/
def collapseDescent {α β : Type u} [HasDefinedness α] [HasDefinedness β]
    (f : α → β) : Prop :=
  ∀ ⦃x y : α⦄, IsUndefined x → IsUndefined y → Collapse.mk (f x) = Collapse.mk (f y)

/-- A strict map with a selected undefined marker. -/
structure StrictMap {α β : Type u} (a₀ : α) (b₀ : β) where
  fn : α → β
  strict : fn a₀ = b₀

end Silmaril.Prelude.DefinednessCategory.Bridge
