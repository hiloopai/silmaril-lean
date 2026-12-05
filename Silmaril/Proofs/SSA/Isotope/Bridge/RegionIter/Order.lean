module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.FreeCodes.Thms

/-! # Proofs: refinement of native regions is refinement of compiled programs -/

public section

namespace Silmaril.Isotope.Morphism.SSAIter

open CategoryTheory CategoryTheory.Limits
open SSA.FiniteSum (sumTy)
open LambdaSSA.Semantics.Categorical (RegionTypingCoherent denoteRegion)
open LetIter.Semantics.Categorical (TypeModel InstructionModel denote envObj)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open LambdaSSA.Acyclic (contextMap)

universe u v w h k

namespace OrderProofs

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ]
  {V : Type v} {C : Type w} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

omit [SymmetricCategory V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  [StrongElgotFreydCategory J] [InstructionModel J M Φ] [HasTy Φ τ] in
theorem transport_le_iff_proof [∀ X Y : C, Preorder (X ⟶ Y)]
    (comp_mono : ∀ {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}, f ≤ f' → g ≤ g' → f ≫ g ≤ f' ≫ g')
    {c : Nat} {β : BoundCtx τ c} {n : Nat} {L : Fin n → τ}
    {x y : J.obj (envObj M (Ctx.nil : Ctx Empty τ) β) ⟶ J.obj (M.obj (sumTy L))} :
    J.map (contextMap M β) ≫ x ≫ J.map (decSum M L) ≤ J.map (contextMap M β) ≫ y ≫ J.map (decSum M L) ↔
      x ≤ y := by
  have := LambdaSSA.Acyclic.contextMap_isIso M β
  have back : ∀ z : J.obj (envObj M (Ctx.nil : Ctx Empty τ) β) ⟶ J.obj (M.obj (sumTy L)),
      z = inv (J.map (contextMap M β)) ≫ (J.map (contextMap M β) ≫ z ≫ J.map (decSum M L)) ≫
        J.map (encSum M L) := fun z => by
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, ← J.map_comp, decSum_encSum, J.map_id, Category.comp_id]
  refine ⟨fun h => ?_, fun h => comp_mono le_rfl (comp_mono h le_rfl)⟩
  rw [back x, back y]
  exact comp_mono le_rfl (comp_mono h le_rfl)

theorem denoteRegion_le_iff_proof [FreydCategory.CentralUnit J] [RegionTypingCoherent (Φ := Φ) J M]
    [∀ X Y : C, Preorder (X ⟶ Y)]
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
    denoteRegion J M hr ≤ denoteRegion J M hr' ↔ denote J M d ≤ denote J M d' := by
  rw [denoteRegion_encodeRegion J M central coh hs hr d, denoteRegion_encodeRegion J M central coh hs' hr' d']
  exact transport_le_iff_proof J M comp_mono

/-- Over free type codes, region coherence holds in every model. -/
theorem denoteRegion_le_iff_freeCodes_proof {α : Type u} [HasTy Φ (Ty α)] (M : TypeModel (Ty α) V)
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
    denoteRegion J M hr ≤ denoteRegion J M hr' ↔ denote J M d ≤ denote J M d' := by
  have := LambdaSSA.Semantics.Categorical.RegionTypingCoherent.freeCodes (Φ := Φ) J M
  exact denoteRegion_le_iff_proof J M comp_mono central coh hs hs' hr hr' d d'

end OrderProofs

/-- A hom inequality that holds for every composition-compatible hom preorder
is an equality: the discrete preorder is one of them. -/
theorem le_forall_orders_iff_proof {D : Type w} [Category.{k} D] {X Y : D} (f g : X ⟶ Y) :
    (∀ (_ord : ∀ X Y : D, Preorder (X ⟶ Y)),
      (∀ {X Y Z : D} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}, f ≤ f' → g ≤ g' → f ≫ g ≤ f' ≫ g') → f ≤ g) ↔
      f = g := by
  constructor
  · intro h
    let ord : ∀ X Y : D, Preorder (X ⟶ Y) := fun _ _ =>
      { le := Eq, le_refl := fun _ => rfl, le_trans := fun _ _ _ => Eq.trans }
    exact h ord (fun {_ _ _ _ _ _ _} hf hg => by
      change _ = _ at hf hg ⊢
      rw [hf, hg])
  · intro e _ _
    exact e ▸ le_rfl

end Silmaril.Isotope.Morphism.SSAIter
