module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Cyclic.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Categorical.Defs

/-! # The bounded reachable cycle, typed and denoted

`loopT_typed` types the erased `loopT` at outward labels `[unit]` with the
single row parameter `unit + unit`. `entryArrow` and `blockArrow` are the
structural arrows of its entry `br 0 (inl ())` and its row
`case x (br 0 (inr ())) (br 1 ())`; `residual` is the arrow of the finite
residual `br 0 ()`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open LambdaSSA.Semantics.Categorical
open LetIter.Semantics.Categorical (TypeModel InstructionModel)
open LetIter.ProofRelevant.Semantics.Categorical (caseWithContext)

universe u₁ u₂ v₁ v₂ u₃

/-- The row parameter type `unit + unit`. -/
abbrev tagTy (τ : Type u₃) [TypeFormers τ] : τ := Silmaril.coprod Silmaril.unit Silmaril.unit

/-- Binary coproduct type formation is injective. Without it the row type of
`loopT` is not determined by its typing, so distinct derivations can choose
different coproduct isomorphisms. -/
def CoprodInjective (τ : Type u₃) [TypeFormers τ] : Prop :=
  ∀ {A B A' B' : τ}, Silmaril.coprod A B = Silmaril.coprod A' B' → A = A' ∧ B = B'

section Typing

variable {τ : Type u₃} [TypeFormers τ] {Φ : Type} [HasTy Φ τ]

theorem entry_typed : Region.HasType (Φ := Φ) ([] : VCtx τ) (.br 0 (.inl .unit)) [tagTy τ, Silmaril.unit] :=
  .br rfl (.inl .unit)

theorem block_typed : Region.HasType (Φ := Φ) ([tagTy τ] : VCtx τ)
    (.case (.var 0) (.br 0 (.inr .unit)) (.br 1 .unit)) [tagTy τ, Silmaril.unit] :=
  .case (.var rfl) (.br rfl (.inr .unit)) (.br rfl .unit)

theorem loopT_typed : Region.HasType ([] : VCtx τ) (loopT Φ).erase [Silmaril.unit] :=
  .cfg (fun _ : Fin 1 => tagTy τ) entry_typed (fun _ => block_typed)

theorem residual_typed : Region.HasType (Φ := Φ) ([] : VCtx τ) (.br 0 .unit) [Silmaril.unit] :=
  .br rfl .unit

end Typing

variable {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  {τ : Type u₃} [TypeFormers τ] (M : TypeModel τ V)

/-- The value `()` at any object. -/
noncomputable abbrev unitV (X : V) : X ⟶ M.obj Silmaril.unit :=
  CartesianMonoidalCategory.toUnit X ≫ M.unitIso.inv

/-- The arrow of the entry `br 0 (inl ())`. -/
noncomputable def entryArrow : J.obj (ctxObj M ([] : VCtx τ)) ⟶ J.obj (labelObj M [tagTy τ, Silmaril.unit]) :=
  (J.map (unitV M _) ≫ J.map (coprod.inl ≫ (M.coprodIso _ _).inv)) ≫
    J.map (labelInject M 0 (rfl : At [tagTy τ, Silmaril.unit] 0 (tagTy τ)))

/-- The arrow of the row `case x (br 0 (inr ())) (br 1 ())`. -/
noncomputable def blockArrow : J.obj (ctxObj M [tagTy τ]) ⟶ J.obj (labelObj M [tagTy τ, Silmaril.unit]) :=
  caseWithContext J
    (J.map (lookup M 0 (rfl : At [tagTy τ] 0 (tagTy τ))) ≫ J.map (M.coprodIso _ _).hom)
    ((J.map (unitV M (ctxObj M [Silmaril.unit, tagTy τ])) ≫ J.map (coprod.inr ≫ (M.coprodIso _ _).inv)) ≫
      J.map (labelInject M 0 (rfl : At [tagTy τ, Silmaril.unit] 0 (tagTy τ))))
    (J.map (unitV M (ctxObj M [Silmaril.unit, tagTy τ])) ≫
      J.map (labelInject M 1 (rfl : At [tagTy τ, Silmaril.unit] 1 Silmaril.unit)))

/-- The arrow of the finite residual `br 0 ()`. -/
noncomputable abbrev residual : J.obj (ctxObj M ([] : VCtx τ)) ⟶ J.obj (labelObj M [Silmaril.unit]) :=
  J.map (unitV M _) ≫ J.map (labelInject M 0 (rfl : At [Silmaril.unit] 0 Silmaril.unit))

/-- The singleton dispatcher of `loopT`: the entry split into outward and
local jumps, iterating the row body by `contextualLoop`. -/
noncomputable abbrev dispatcher :
    J.obj (ctxObj M ([] : VCtx τ)) ⟶ J.obj (labelObj M [Silmaril.unit]) :=
  caseWithContext J (entryArrow J M ≫ J.map (labelAppendSplit M [tagTy τ] [Silmaril.unit]))
    (J.map (CartesianMonoidalCategory.snd (ctxObj M ([] : VCtx τ)) (labelObj M [Silmaril.unit])))
    (LetIter.ProofRelevant.Semantics.Categorical.contextualLoop J
      (J.map (ctxObj M ([] : VCtx τ) ◁ singletonLabelPayload M (tagTy τ)) ≫ blockArrow J M ≫
        J.map (labelAppendSplit M [tagTy τ] [Silmaril.unit])))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic
