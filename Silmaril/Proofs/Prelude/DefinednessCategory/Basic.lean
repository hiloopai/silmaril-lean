module

public import Silmaril.Prelude.DefinednessCategory.Defs
import Mathlib.CategoryTheory.Types.Basic

public section

namespace Silmaril.Proofs.Prelude.DefinednessCategory

universe u v

open CategoryTheory
open Silmaril.Prelude.DefinednessCategory

 theorem bothToDefined_hom_range_iff {X Y : BothObj} (f : (bothToDefined.obj X) ⟶ bothToDefined.obj Y) :
    (∃ g : X ⟶ Y, bothToDefined.map g = f) ↔
      ∀ ⦃x⦄, ¬ X.D x → ¬ Y.D (f.fn x) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact g.preservesUndefined
  · intro h
    exact ⟨⟨f.fn, f.preserves, h⟩, rfl⟩

 theorem bothToUndefined_hom_range_iff {X Y : BothObj} (f : (bothToUndefined.obj X) ⟶ bothToUndefined.obj Y) :
    (∃ g : X ⟶ Y, bothToUndefined.map g = f) ↔
      ∀ ⦃x⦄, X.D x → Y.D (f.fn x) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact g.preservesDefined
  · intro h
    exact ⟨⟨f.fn, h, f.preserves⟩, rfl⟩

 theorem both_hom_iff {X Y : BothObj} (f : X → Y) :
    (∃ h : X ⟶ Y, h.fn = f) ↔
      PreservesDefinednessBy X.D Y.D f := by
  constructor
  · rintro ⟨⟨_, hd, hu⟩, rfl⟩
    exact ⟨hd, hu⟩
  · rintro ⟨hd, hu⟩
    exact ⟨⟨f, hd, hu⟩, rfl⟩


end Silmaril.Proofs.Prelude.DefinednessCategory
