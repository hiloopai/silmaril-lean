module

public import Silmaril.Prelude.DefinednessCategory.Bridge.Defs
public import Silmaril.Prelude.Definedness.Copy.Thms
public import Silmaril.Prelude.Definedness.Collapse.Thms
import Silmaril.Proofs.Prelude.DefinednessCategory.Bridge.Basic

@[expose] public section

namespace Silmaril.Prelude.DefinednessCategory.Bridge

open Silmaril CategoryTheory

universe u v

/-- Collapse descent is exactly constancy modulo the target collapse relation on undefined inputs. -/
theorem collapseDescent_iff {α β : Type u} [HasDefinedness α] [HasDefinedness β] {f : α → β} :
    collapseDescent f ↔
      ∀ ⦃x y : α⦄, IsUndefined x → IsUndefined y →
        (f x = f y ∨ (IsUndefined (f x) ∧ IsUndefined (f y))) := by
  simp [collapseDescent, Collapse.mk_eq_mk_iff]

/-- A map preserving undefinedness descends through the collapse of both carriers. -/
theorem collapseDescent_of_preservesUndefined {α β : Type u} [HasDefinedness α] [HasDefinedness β]
    {f : α → β} (hf : PreservesUndefined f) : collapseDescent f := by
  intro x y hx hy
  exact Collapse.mk_eq_mk_of_isUndefined (hf x hx) (hf y hy)

/-- The factor through the collapse is unique when its representative equation is fixed. -/
theorem collapse_factor_exists {α β : Type u} [HasDefinedness α] [HasDefinedness β]
    {f : α → β} (h : collapseDescent f) :
    ∃ g : Collapse α → Collapse β, ∀ x, g (Collapse.mk x) = Collapse.mk (f x) := by
  exact ⟨Collapse.lift (fun x => Collapse.mk (f x)) h, fun x => rfl⟩

/-- A strict map preserves undefinedness when the source marker is the unique undefined value. -/
theorem strict_preservesUndefined_of_unique {α β : Type u} [HasDefinedness α] [HasDefinedness β]
    {a₀ : α} {b₀ : β} (hb : IsUndefined b₀)
    (hunique : ∀ a, IsUndefined a → a = a₀) {f : StrictMap a₀ b₀} :
    PreservesUndefined f.fn := by
  intro a ha
  rw [hunique a ha, f.strict]
  exact hb

/-- Classically, preserving undefinedness is reflecting definedness. -/
theorem preservesUndefined_iff_reflectsDefined {α β : Type u}
    [HasDefinedness α] [HasDefinedness β] {f : α → β} :
    PreservesUndefined f ↔ ∀ a, IsDefined (f a) → IsDefined a := by
  classical
  constructor
  · intro h a hf
    by_contra ha
    exact h a ha hf
  · intro h a ha hf
    exact ha (h a hf)

end Silmaril.Prelude.DefinednessCategory.Bridge
