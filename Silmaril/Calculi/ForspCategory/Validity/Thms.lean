module

public import Silmaril.Calculi.ForspCategory.Validity.Defs

/-! # The indexed category of Forsp programs modulo valid equations -/

@[expose] public section
namespace Silmaril.Calculi.ForspCategory

open CategoryTheory

variable {A B C : Signature}

theorem projectValid_eq_iff (p q : A.Code) :
    (projectValid A).map p.arrow = (projectValid A).map q.arrow ↔ Valid (.eq p q) :=
  CategoryTheory.Quotient.functor_map_eq_iff _ _ _

theorem Model.validSemantics_factors (M : Model A) :
    projectValid A ⋙ M.validSemantics = M.functor :=
  CategoryTheory.Quotient.lift_spec ..

theorem renameValid_factors (σ : A ⟶ B) :
    projectValid A ⋙ renameValid σ = renamingFunctor σ ⋙ projectValid B :=
  CategoryTheory.Quotient.lift_spec ..

theorem renameValid_id (A : Signature) : renameValid (𝟙 A) = 𝟭 (ValidPrograms A) := by
  apply CategoryTheory.Quotient.lift_unique'
  change projectValid A ⋙ renameValid (𝟙 A) = projectValid A ⋙ 𝟭 _
  rw [renameValid_factors, renamingFunctor_id, Functor.id_comp, Functor.comp_id]

theorem renameValid_comp (σ : A ⟶ B) (τ : B ⟶ C) :
    renameValid (σ ≫ τ) = renameValid σ ⋙ renameValid τ := by
  apply CategoryTheory.Quotient.lift_unique'
  change renamingFunctor (σ ≫ τ) ⋙ projectValid C = renamingFunctor σ ⋙ renamingFunctor τ ⋙ projectValid C
  rw [renamingFunctor_comp, Functor.assoc]

/-- The categorical semantics commutes with the model reduct. -/
theorem Model.validSemantics_reduct (σ : A ⟶ B) (M : Model B) :
    (M.reduct σ).validSemantics = renameValid σ ⋙ M.validSemantics := by
  apply CategoryTheory.Quotient.lift_unique'
  change renamingFunctor (σ ≫ M.names) ⋙ semantics M.rules M.spec =
    renamingFunctor σ ⋙ renamingFunctor M.names ⋙ semantics M.rules M.spec
  rw [renamingFunctor_comp, Functor.assoc]

/-- An alphabet-indexed target for translations modulo valid equations. -/
def categories : Signature ⥤ Cat.{0, 0} where
  obj A := Cat.of (ValidPrograms A)
  map σ := (renameValid σ).toCatHom
  map_id A := congrArg Functor.toCatHom (renameValid_id A)
  map_comp σ τ := congrArg Functor.toCatHom (renameValid_comp σ τ)

end Silmaril.Calculi.ForspCategory
