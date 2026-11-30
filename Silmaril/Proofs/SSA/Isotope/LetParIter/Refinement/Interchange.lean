module

public import Silmaril.SSA.Isotope.LetParIter.Categorical.Thms
import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Thms
import Silmaril.Semantics.Categories.Freyd.Parallel.Thms
import Silmaril.Proofs.SSA.Isotope.LetParIter.Categorical.Environment

public section

namespace Silmaril.Isotope.LetParIter.Refinement

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped MonoidalCategory
open Categorical (Laws denote splitContext envPair_leftResult envPair_underBinder)
open Parallel (Derivation)
open LetIter.Semantics.Categorical
  (TypeModel InstructionModel envObj envPairHom envRenameMap envSnocIso extend_postmap)
open LetIter.ProofRelevant.Semantics.Categorical (extend)

set_option backward.isDefEq.respectTransparency false

universe v₁ v₂ u₁ u₂ u v w

variable {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] [∀ X Y : C, Preorder (X ⟶ Y)]
  (J : V ⥤ C) [StrongElgotFreydCategory J] (P : FreydCategory.OrderedParallel J)
  {τ : Type u} [TypeFormers τ] (M : TypeModel τ V)
  {ν : Type v} [DecidableEq ν] {Φ : Type w} [HasTy Φ τ] [InstructionModel J M Φ]
  {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n}

private theorem par_projections {X Y D E : V} (f : J.obj X ⟶ J.obj D)
    (g : J.obj Y ⟶ J.obj E) :
    P.par (J.map (fst X Y) ≫ f) (J.map (snd X Y) ≫ g) = P.tensor f g := by
  rw [FreydCategory.OrderedParallel.par, ← P.pure_pre, ← Category.assoc]
  change P.par (J.map (fst X Y)) (J.map (snd X Y)) ≫ P.tensor f g = _
  rw [P.par_maps, lift_fst_snd, J.map_id, Category.id_comp]

theorem staged_le_independent_proof (L : Laws J P)
    (comp_mono : ∀ {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z},
      f ≤ f' → g ≤ g' → f ≫ g ≤ f' ≫ g')
    {a b : Tm ν Φ n} {f g : Tm ν Φ (n + 1)} {A B D E : τ}
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b B)
    (df : Derivation Φ Γ (.snoc β A) f D) (dg : Derivation Φ Γ (.snoc β B) g E) :
    denote J P M (.let₂ (.par da db) (.par (Typing.leftResult df) (Typing.underBinder dg))) ≤
      denote J P M (.par (.let₁ da df) (.let₁ db dg)) := by
  let h := J.map (envSnocIso M Γ β A).hom ≫ denote J P M df
  let k := J.map (envSnocIso M Γ β B).hom ≫ denote J P M dg
  have route : J.map (envPairHom M Γ β A B) ≫
      P.par (denote J P M (Typing.leftResult (B := B) df))
        (denote J P M (Typing.underBinder (X := A) dg)) =
      J.map (splitContext (envObj M Γ β) (M.obj A) (M.obj B)) ≫ P.tensor h k := by
    rw [P.par_reindex]
    simp only [Typing.leftResult, Typing.underBinder, Categorical.denote_rename,
      ← J.map_comp_assoc, envPair_leftResult, envPair_underBinder]
    simp only [J.map_comp, Category.assoc]
    rw [← P.par_reindex, par_projections]
  have staged :
      denote J P M (.let₂ (.par da db) (.par (Typing.leftResult df) (Typing.underBinder dg))) =
        (P.par (extend J (denote J P M da)) (extend J (denote J P M db)) ≫ P.tensor h k) ≫
          J.map (M.productIso D E).inv := by
    simp only [denote, LetIter.ProofRelevant.Semantics.Categorical.bind,
      MonoidalCategory.id_tensorHom]
    rw [← Category.assoc (extend J _) (J.map (_ ◁ _)), ← extend_postmap]
    simp only [Category.assoc, ← J.map_comp, Iso.inv_hom_id, J.map_id, Category.comp_id]
    rw [← Category.assoc (J.map (envPairHom M Γ β A B)), route]
    simp only [← Category.assoc]
    rw [← L.extend_par (denote J P M da) (denote J P M db)]
  rw [staged]
  simp only [denote, LetIter.ProofRelevant.Semantics.Categorical.bind]
  apply comp_mono _ le_rfl
  simp only [FreydCategory.OrderedParallel.par, Category.assoc]
  exact comp_mono le_rfl (P.lax_comp _ _ h k)

end Silmaril.Isotope.LetParIter.Refinement
