module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Silmaril.Semantics.Categories.Duoidal.Defs

@[expose] public section

namespace Silmaril.Semantics.Categories.Duoidal

open CategoryTheory
open scoped CategoryTheory.MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [M : MonoidalCategory C] [BraidedCategory C]

/-- The same-tensor duoidal structure of a braided monoidal category. Interchange
is the tensor bifunctor's comparison, which braids the two middle factors.
The unit multiplication and comultiplication are the left unitor at the unit and
its inverse. See Garner and López Franco, *Commutativity*, §2.1, Example 2. -/
def Structure.ofBraided : Structure M M where
  χ := MonoidalCategory.tensorμ
  μ := (λ_ (𝟙_ C)).hom
  δ := (λ_ (𝟙_ C)).inv
  u := 𝟙 (𝟙_ C)
  χ_natural f g h k := MonoidalCategory.tensorμ_natural f g h k
  χ_seq_assoc A B X Y Z W := by
    simpa only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] using
      MonoidalCategory.tensor_associativity A B X Y Z W
  χ_seq_leftUnit A B := by
    simpa only [MonoidalCategory.tensorHom_id] using
      (MonoidalCategory.tensor_left_unitality A B).symm
  χ_seq_rightUnit A B := by
    simpa only [MonoidalCategory.id_tensorHom] using
      (MonoidalCategory.tensor_right_unitality A B).symm
  μ_assoc := by monoidal
  μ_leftUnit := by monoidal
  μ_rightUnit := by monoidal
  χ_par_assoc A B E X Y Z := by
    simpa only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] using
      MonoidalCategory.associator_monoidal A B E X Y Z
  δ_assoc := by monoidal
  χ_par_leftUnitor A B := by
    simpa only [MonoidalCategory.tensorHom_id] using
      (MonoidalCategory.leftUnitor_monoidal A B).symm
  χ_par_rightUnitor A B := by
    simpa only [MonoidalCategory.id_tensorHom] using
      (MonoidalCategory.rightUnitor_monoidal A B).symm
  δ_leftCounit := by monoidal
  δ_rightCounit := by monoidal

end Silmaril.Semantics.Categories.Duoidal
