module

public import Silmaril.Calculi.ForspTypedCategory.Realization.Defs
import Silmaril.Proofs.Calculi.ForspTypedCategory.Realization

/-! # A joint interpretation of typed values and runtime stores -/

@[expose] public section
namespace Silmaril.Calculi.ForspTypedCategory

open CategoryTheory

variable {A B C : Interface}

theorem lift_id (z : Realization A) : lift (𝟙 A) z = z := Proofs.lift_id z

theorem lift_comp (f : A ⟶ B) (g : B ⟶ C) (z : Realization A) :
    lift (f ≫ g) z = lift g (lift f z) := Proofs.lift_comp f g z

/-- Thread both the mathematical input and its runtime representative. -/
noncomputable def realizations : Interface ⥤ Type where
  obj := Realization
  map f := ↾(lift f)
  map_id _ := by ext z; exact lift_id z
  map_comp f g := by ext z; exact lift_comp f g z

/-- Projection to the abstract semantics commutes with every typed arrow. -/
noncomputable def toMeaning : realizations ⟶ semantics where
  app _ := ↾Realization.point
  naturality _ _ _ := rfl

end Silmaril.Calculi.ForspTypedCategory
