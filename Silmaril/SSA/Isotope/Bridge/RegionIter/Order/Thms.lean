module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.RegionIter.Order

/-! # Refinement of native regions is refinement of their compiled programs

Model by model, in the hom order of the computation category: a preorder on
each hom set with composition monotone in both arguments. This is the
hypothesis form that `LetParIter.Refinement` already uses with
`OrderedParallel`; `Refinement.Models.OrderedCategory` is its partial-order
class form.

- `transport_le_iff`: the context comparison `contextMap` and the exit
  decoder `decSum` are monotone, and order-reflecting by their inverses
  (`inv (J.map contextMap)` and `encSum`).
- `denoteRegion_le_iff`: for every pair of typed native regions (full syntax,
  nested CFGs included), `denoteRegion` arrows are ordered exactly when the
  LetIter arrows of their compiled programs `SSAIter.encodeRegion` are. This
  needs `RegionTypingCoherent`, LetIter typing coherence and central diagonals
  (#7745). Over free type codes `RegionTypingCoherent` is automatic
  (`denoteRegion_le_iff_freeCodes`).
- `le_forall_orders_iff`: quantifying a hom inequality over all
  composition-compatible hom preorders gives exactly equality, since the
  discrete preorder is among them. A model-class refinement notion that
  ranges over every order would therefore be validity. A genuine refinement
  class must fix or constrain the order.

Not covered here: soundness of syntactic LetIter refinement
(`LetIter.LocallyNameless.Refinement`) for these hom orders. Composition
monotonicity is not enough. A proof would also need monotone whiskering in `C`
(as in `Refinement.Models.OrderedPremonoidal`, for `extend`), monotone
`caseWithContext` and monotone `contextualLoop` in its body. No lemma on main
gives monotone iteration for `Iteration C`, and no theorem derives LetIter
refinement soundness in ordered strong Elgot Freyd models.
-/

public section

namespace Silmaril.Isotope.Morphism.SSAIter

open CategoryTheory CategoryTheory.Limits
open SSA.FiniteSum (sumTy)
open LambdaSSA.Semantics.Categorical (RegionTypingCoherent denoteRegion)
open LetIter.Semantics.Categorical (TypeModel InstructionModel denote envObj)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open LambdaSSA.Acyclic (contextMap)

universe u v w h k

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ]
  {V : Type v} {C : Type w} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]

omit [SymmetricCategory V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  [StrongElgotFreydCategory J] [HasTy Φ τ] in
/-- The transports are monotone and order-reflecting. -/
theorem transport_le_iff (M : TypeModel τ V) [∀ X Y : C, Preorder (X ⟶ Y)]
    (comp_mono : ∀ {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}, f ≤ f' → g ≤ g' → f ≫ g ≤ f' ≫ g')
    {c : Nat} {β : BoundCtx τ c} {n : Nat} {L : Fin n → τ}
    {x y : J.obj (envObj M (Ctx.nil : Ctx Empty τ) β) ⟶ J.obj (M.obj (sumTy L))} :
    J.map (contextMap M β) ≫ x ≫ J.map (decSum M L) ≤ J.map (contextMap M β) ≫ y ≫ J.map (decSum M L) ↔
      x ≤ y :=
  OrderProofs.transport_le_iff_proof J M comp_mono

/-- **Native refinement is compiled refinement, model by model.** -/
theorem denoteRegion_le_iff (M : TypeModel τ V) [InstructionModel J M Φ] [FreydCategory.CentralUnit J]
    [RegionTypingCoherent (Φ := Φ) J M] [∀ X Y : C, Preorder (X ⟶ Y)]
    (comp_mono : ∀ {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}, f ≤ f' → g ≤ g' → f ≫ g ≤ f' ≫ g')
    (central : ∀ X : V, PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv))
    (coh : LetIter.Semantics.Categorical.TypingCoherent (ν := Empty) J M Φ)
    {r r' : LambdaSSA.Region Φ} {labels n : Nat} (hs : r.Scoped labels n) (hs' : r'.Scoped labels n)
    {L : Fin labels → τ} {β : BoundCtx τ n}
    (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L))
    (hr' : LambdaSSA.Region.HasType β.toList r' (List.ofFn L))
    (d : IDer Φ (Ctx.nil : Ctx Empty τ) β (encodeRegion r hs) (sumTy L))
    (d' : IDer Φ (Ctx.nil : Ctx Empty τ) β (encodeRegion r' hs') (sumTy L)) :
    denoteRegion J M hr ≤ denoteRegion J M hr' ↔ denote J M d ≤ denote J M d' :=
  OrderProofs.denoteRegion_le_iff_proof J M comp_mono central coh hs hs' hr hr' d d'

/-- Over free type codes, with no region-coherence hypothesis. -/
theorem denoteRegion_le_iff_freeCodes {α : Type u} [HasTy Φ (Ty α)] (M : TypeModel (Ty α) V)
    [InstructionModel J M Φ] [FreydCategory.CentralUnit J] [∀ X Y : C, Preorder (X ⟶ Y)]
    (comp_mono : ∀ {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}, f ≤ f' → g ≤ g' → f ≫ g ≤ f' ≫ g')
    (central : ∀ X : V, PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv))
    (coh : LetIter.Semantics.Categorical.TypingCoherent (ν := Empty) J M Φ)
    {r r' : LambdaSSA.Region Φ} {labels n : Nat} (hs : r.Scoped labels n) (hs' : r'.Scoped labels n)
    {L : Fin labels → Ty α} {β : BoundCtx (Ty α) n}
    (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L))
    (hr' : LambdaSSA.Region.HasType β.toList r' (List.ofFn L))
    (d : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β (encodeRegion r hs) (sumTy L))
    (d' : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β (encodeRegion r' hs') (sumTy L)) :
    denoteRegion J M hr ≤ denoteRegion J M hr' ↔ denote J M d ≤ denote J M d' :=
  OrderProofs.denoteRegion_le_iff_freeCodes_proof J M comp_mono central coh hs hs' hr hr' d d'

/-- **All compatible hom orders collapse to equality.** -/
theorem le_forall_orders_iff {D : Type w} [Category.{k} D] {X Y : D} (f g : X ⟶ Y) :
    (∀ (_ord : ∀ X Y : D, Preorder (X ⟶ Y)),
      (∀ {X Y Z : D} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}, f ≤ f' → g ≤ g' → f ≫ g ≤ f' ≫ g') → f ≤ g) ↔
      f = g :=
  le_forall_orders_iff_proof f g

end Silmaril.Isotope.Morphism.SSAIter
