module

public import Silmaril.Semantics.Categories.Duoidal.Defs

public section

namespace Silmaril.Semantics.Categories.Duoidal

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

/-- Every choice of hom partial orders on a thin category makes composition and
both tensors monotone. -/
theorem Pos.ofThin (seq par : MonoidalCategory C) [Quiver.IsThin C]
    [∀ X Y : C, PartialOrder (X ⟶ Y)] : Pos seq par := by
  constructor <;> intros <;> exact le_of_eq (Subsingleton.elim _ _)

end Silmaril.Semantics.Categories.Duoidal
