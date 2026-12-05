module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Thms

/-! # Proofs: syntactic refinement of compiled programs orders native regions -/

public section

namespace Silmaril.Isotope.Morphism.SSAIter

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open SSA.FiniteSum (sumTy)
open LambdaSSA.Semantics.Categorical (denoteRegion)
open LetIter.Semantics.Categorical (TypeModel InstructionModel denote)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

theorem denoteRegion_le_of_refinement_proof {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
    {V C : Type 1} [Category.{0} V] [Category.{0} C]
    [CartesianMonoidalCategory V] [SymmetricCategory V]
    [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
    [HasFiniteCoproducts V] [HasFiniteCoproducts C]
    [DistributiveTensor V] [DistributivePremonoidalCategory C]
    [Iteration C] [ElgotCategory C] [∀ X Y : C, Preorder (X ⟶ Y)]
    (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
    (L : LetIter.Semantics.Categorical.Ordered.Laws C)
    (M : TypeModel (Ty α) V) [InstructionModel J M Φ]
    (coh : LetIter.Semantics.Categorical.TypingCoherent (ν := Empty) J M Φ)
    (shared : ∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
      Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e)
    (pureInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {Rel : LetIter.LocallyNameless.TypedRelation Empty Φ (Ty α)}
    (hR : ∀ {n : Nat} {β : BoundCtx (Ty α) n} {a b : ITm Empty Φ n} {A : Ty α}, Rel β a b A →
      ∀ (da : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β a A) (db : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β b A),
        denote J M da ≤ denote J M db)
    {r r' : LambdaSSA.Region Φ} {labels n : Nat} (hs : r.Scoped labels n) (hs' : r'.Scoped labels n)
    {L' : Fin labels → Ty α} {β : BoundCtx (Ty α) n}
    (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L'))
    (hr' : LambdaSSA.Region.HasType β.toList r' (List.ofFn L'))
    (h : LetIter.LocallyNameless.Refinement pe (Ctx.nil : Ctx Empty (Ty α)) Rel β (encodeRegion r hs)
      (encodeRegion r' hs') (sumTy L')) :
    denoteRegion J M hr ≤ denoteRegion J M hr' := by
  have central : ∀ X : V, PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv) := fun X => by
    obtain ⟨e, he⟩ := shared X X
    exact LetIter.Semantics.Categorical.duplicate_central_of_tensor_eqToIso J _ e he
  obtain ⟨d⟩ := encodeRegion_derivation hs hr
  obtain ⟨d'⟩ := encodeRegion_derivation hs' hr'
  exact (denoteRegion_le_iff_freeCodes J M L.comp_mono central coh hs hs' hr hr' d d').2
    (LetIter.Semantics.Categorical.Ordered.denote_le_of_refinement_shared J L M coh shared pureInstr hR h d d')

end Silmaril.Isotope.Morphism.SSAIter
