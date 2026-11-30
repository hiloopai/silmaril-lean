module

public import Silmaril.SSA.Isotope.LetParIter.Categorical.Laws.Defs
public import Silmaril.SSA.Isotope.LetParIter.Substitution.Defs
import Silmaril.SSA.Isotope.LetIter.Categorical.Parallel.Thms
import Silmaril.Proofs.SSA.Isotope.LetParIter.Refinement.Interchange

/-! # Ordered refinement of fixed LetParIter derivations

Both schedules below evaluate into the same ordered hom. The comparison comes from
`OrderedParallel.lax_comp` after value routing through the product binder. The
structural interchange χ of a duoidal category instead has source and target
given by different tensor expressions.
-/

public section

namespace Silmaril.Isotope.LetParIter.Refinement

open CategoryTheory CategoryTheory.Limits
open Categorical (Laws denote)
open Parallel (Derivation)
open LetIter.Semantics.Categorical (TypeModel InstructionModel par_id_left_eq_extend)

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

/-- Running both first stages before starting either continuation refines running the two
let chains independently in parallel. The typed renamings give each continuation the
original environment and its own branch result. Both arrows have source
`J.obj (envObj M Γ β)` and target `J.obj (M.obj (product D E))`.
Of the fields of `Laws`, the proof uses `extend_par`. -/
theorem staged_le_independent (L : Laws J P)
    (comp_mono : ∀ {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z},
      f ≤ f' → g ≤ g' → f ≫ g ≤ f' ≫ g')
    {a b : Tm ν Φ n} {f g : Tm ν Φ (n + 1)} {A B D E : τ}
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b B)
    (df : Derivation Φ Γ (.snoc β A) f D) (dg : Derivation Φ Γ (.snoc β B) g E) :
    denote J P M (.let₂ (.par da db) (.par (Typing.leftResult df) (Typing.underBinder dg))) ≤
      denote J P M (.par (.let₁ da df) (.let₁ db dg)) :=
  staged_le_independent_proof J P M L comp_mono da db df dg

variable (comp_mono : ∀ {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z},
  f ≤ f' → g ≤ g' → f ≫ g ≤ f' ≫ g')

include comp_mono

/-- Refinement is preserved in the initializer and the continuation of a typed let. -/
theorem let₁_mono {a a' : Tm ν Φ n} {b b' : Tm ν Φ (n + 1)} {A B : τ}
    {da : Derivation Φ Γ β a A} {da' : Derivation Φ Γ β a' A}
    {db : Derivation Φ Γ (.snoc β A) b B} {db' : Derivation Φ Γ (.snoc β A) b' B}
    (ha : denote J P M da ≤ denote J P M da') (hb : denote J P M db ≤ denote J P M db') :
    denote J P M (.let₁ da db) ≤ denote J P M (.let₁ da' db') := by
  simp only [denote, LetIter.ProofRelevant.Semantics.Categorical.bind, ← par_id_left_eq_extend P]
  exact comp_mono (P.par_mono (fun _ _ h => comp_mono le_rfl h) le_rfl ha) (comp_mono le_rfl hb)

/-- Refinement is preserved in both branches of typed parallel pairing. -/
theorem par_mono {a a' b b' : Tm ν Φ n} {A B : τ}
    {da : Derivation Φ Γ β a A} {da' : Derivation Φ Γ β a' A}
    {db : Derivation Φ Γ β b B} {db' : Derivation Φ Γ β b' B}
    (ha : denote J P M da ≤ denote J P M da') (hb : denote J P M db ≤ denote J P M db') :
    denote J P M (.par da db) ≤ denote J P M (.par da' db') := by
  simp only [denote]
  exact comp_mono (P.par_mono (fun _ _ h => comp_mono le_rfl h) ha hb) le_rfl

end Silmaril.Isotope.LetParIter.Refinement
