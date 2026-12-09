module

public import Silmaril.Proofs.SSA.Isotope.Bridge.RegionIter.Region
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms

/-! # Proofs: native region validity through the region compiler -/

public section

universe u v w h k

namespace Silmaril.Isotope.Morphism.SSAIter

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open SSA.FiniteSum (sumTy)
open LambdaSSA.Semantics.Categorical (labelObj ctxObj RegionDenotes RegionTypingCoherent denoteRegion)
open LetIter.Semantics.Categorical (TypeModel InstructionModel denote envObj)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open LambdaSSA.Acyclic (contextMap)
open LambdaSSA.Acyclic.FlatLetCase (RepairedRegionValidity RepairedCoherentValidity)
open LetIter.Semantics.Categorical.Syntactic (RepairedLocallySmallValidity)

attribute [-simp] SSA.FiniteSum.sumTy_succ SSA.FiniteSum.sumTy_zero

section Model

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ]
  {V : Type v} {C : Type w} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

omit [SymmetricCategory V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  [StrongElgotFreydCategory J] [InstructionModel J M Φ] [HasTy Φ τ] in
theorem transport_cancel_sum_proof {c : Nat} {β : BoundCtx τ c} {n : Nat} {L : Fin n → τ}
    {x y : J.obj (envObj M Γ₀ β) ⟶ J.obj (M.obj (sumTy L))} :
    J.map (contextMap M β) ≫ x ≫ J.map (decSum M L) =
        J.map (contextMap M β) ≫ y ≫ J.map (decSum M L) ↔ x = y := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  have := LambdaSSA.Acyclic.contextMap_isIso M β
  have e' := (cancel_epi (J.map (contextMap M β))).1 e
  have back : ∀ z : J.obj (envObj M Γ₀ β) ⟶ J.obj (M.obj (sumTy L)),
      z = (z ≫ J.map (decSum M L)) ≫ J.map (encSum M L) := fun z => by
    rw [Category.assoc, ← J.map_comp, SumProofs.decSum_encSum, J.map_id, Category.comp_id]
  rw [back x, back y, e']

theorem encodeRegion_denotes_proof [FreydCategory.CentralUnit J]
    (central : ∀ X : V, PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv))
    {r : LambdaSSA.Region Φ} {labels n : Nat} (hs : r.Scoped labels n) {L : Fin labels → τ}
    {β : BoundCtx τ n} (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L)) :
    ∃ d : IDer Φ Γ₀ β (encodeRegion r hs) (sumTy L),
      RegionDenotes J M hr (J.map (contextMap M β) ≫ denote J M d ≫ J.map (decSum M L)) :=
  RegionProofs.encodeRegionWith_denotes J M central r hs (RegionProofs.inject_sound J M L) hr

theorem denoteRegion_encodeRegion_proof [FreydCategory.CentralUnit J] [RegionTypingCoherent (Φ := Φ) J M]
    (central : ∀ X : V, PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv))
    (coh : LetIter.Semantics.Categorical.TypingCoherent (ν := Empty) J M Φ)
    {r : LambdaSSA.Region Φ} {labels n : Nat} (hs : r.Scoped labels n) {L : Fin labels → τ}
    {β : BoundCtx τ n} (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L))
    (d : IDer Φ Γ₀ β (encodeRegion r hs) (sumTy L)) :
    denoteRegion J M hr = J.map (contextMap M β) ≫ denote J M d ≫ J.map (decSum M L) := by
  obtain ⟨d', hd'⟩ := encodeRegion_denotes_proof J M central hs hr
  rw [coh d d']
  exact (hd'.eq_denote J M).symm

end Model

section Classes

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

theorem encodeRegion_regionValidity_iff_proof {r r' : LambdaSSA.Region Φ} {labels n : Nat}
    (hs : r.Scoped labels n) (hs' : r'.Scoped labels n) {L : Fin labels → τ} {β : BoundCtx τ n}
    (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L))
    (hr' : LambdaSSA.Region.HasType β.toList r' (List.ofFn L))
    (da : IDer Φ (Ctx.nil : Ctx Empty τ) β (encodeRegion r hs) (sumTy L))
    (db : IDer Φ (Ctx.nil : Ctx Empty τ) β (encodeRegion r' hs') (sumTy L)) :
    RepairedRegionValidity pe hr hr' ↔ RepairedCoherentValidity pe da db := by
  constructor
  · intro H V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ _ coh shared pure
    have central : ∀ X : V, PremonoidalCategory.IsCentral
        (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
          (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv) := fun X => by
      obtain ⟨e, he⟩ := shared X X
      exact LetIter.Semantics.Categorical.duplicate_central_of_tensor_eqToIso J _ e he
    have H' := H J M coh shared pure
    rw [denoteRegion_encodeRegion_proof J M central coh hs hr da,
      denoteRegion_encodeRegion_proof J M central coh hs' hr' db] at H'
    exact (transport_cancel_sum_proof J M).1 H'
  · intro H V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ _ coh shared pure
    have central : ∀ X : V, PremonoidalCategory.IsCentral
        (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
          (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv) := fun X => by
      obtain ⟨e, he⟩ := shared X X
      exact LetIter.Semantics.Categorical.duplicate_central_of_tensor_eqToIso J _ e he
    rw [denoteRegion_encodeRegion_proof J M central coh hs hr da,
      denoteRegion_encodeRegion_proof J M central coh hs' hr' db, H J M coh shared pure]

end Classes

end Silmaril.Isotope.Morphism.SSAIter
