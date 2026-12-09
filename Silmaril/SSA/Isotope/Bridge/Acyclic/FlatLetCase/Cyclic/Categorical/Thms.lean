module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Cyclic.Categorical.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Cyclic.Categorical

/-! # The bounded reachable cycle, by Elgot unfolding

The categorical counterpart of `Cyclic.run`. In every strong Elgot Freyd
model (`[Iteration C] [ElgotCategory C] [StrongElgotFreydCategory J]`, any
`InstructionModel`; no coherence class and no central unit):

- `dispatcher_eq`: the singleton dispatcher of `loopT` (entry split, then
  `contextualLoop` of the row body) equals the arrow of the finite residual
  `br 0 ()`. The proof unfolds `contextualLoop` twice by
  `contextualLoop_fixpoint`: the first unfolding takes the back edge with
  state `inr ()`, the second exits.
- `loopT_denotes`: hence the residual arrow is a structural denotation
  (`RegionDenotes`) of the exact typed `loopT`.
- `loopT_unique` and `denoteRegion_loopT`: if binary coproduct type formation
  is injective (`CoprodInjective`, true for `Ty α` by `coprodInjective_ty`),
  every structural denotation of `loopT` is the residual arrow, so the
  chosen `denoteRegion` is too. `denoteRegion_loopT_of_coherent` gets the
  same conclusion from `RegionTypingCoherent` instead.

Representation limit: without `CoprodInjective`, typing alone does not
determine the row type (`Card` collapses `coprod` to `+`), and different
typing derivations can read the row tag through different coproduct
isomorphisms; `loopT_denotes` still holds, uniqueness is not claimed.

The generic `loop_step_inr`, `loop_step_inl` and `dispatch_two` are the pure
state Elgot unfoldings used above. They certify one finite run; they say
nothing about loops whose exit is not reached by a bounded unfolding.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open CartesianMonoidalCategory (lift snd)
open LambdaSSA.Semantics.Categorical
open LetIter.Semantics.Categorical (TypeModel InstructionModel)
open LetIter.ProofRelevant.Semantics.Categorical (contextualLoop caseWithContext)

universe u₁ u₂ v₁ v₂ u₃

theorem coprodInjective_ty {α : Type u₃} : CoprodInjective (Ty α) := fun h => Ty.coprod.inj h

variable {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]

section Unfold

variable {R A B : V}

/-- One Elgot unfolding of a contextual loop whose body continues from a pure state. -/
theorem loop_step_inr (f : J.obj (R ⊗ A) ⟶ J.obj (B ⨿ A)) (p s : R ⟶ A)
    (h : J.map (lift (𝟙 R) p) ≫ f = J.map s ≫ J.map coprod.inr) :
    J.map (lift (𝟙 R) p) ≫ contextualLoop J f = J.map (lift (𝟙 R) s) ≫ contextualLoop J f :=
  loop_step_inr_proof J f p s h

/-- One Elgot unfolding of a contextual loop whose body exits from a pure state. -/
theorem loop_step_inl (f : J.obj (R ⊗ A) ⟶ J.obj (B ⨿ A)) (p : R ⟶ A) (s : R ⟶ B)
    (h : J.map (lift (𝟙 R) p) ≫ f = J.map s ≫ J.map coprod.inl) :
    J.map (lift (𝟙 R) p) ≫ contextualLoop J f = J.map s :=
  loop_step_inl_proof J f p s h

/-- A dispatcher that enters its loop once, jumps back once and then exits denotes that exit. -/
theorem dispatch_two (ent : J.obj R ⟶ J.obj (B ⨿ A)) (f : J.obj (R ⊗ A) ⟶ J.obj (B ⨿ A))
    (q₁ q₂ : R ⟶ A) (q₃ : R ⟶ B) (hent : ent = J.map q₁ ≫ J.map coprod.inr)
    (h₁ : J.map (lift (𝟙 R) q₁) ≫ f = J.map q₂ ≫ J.map coprod.inr)
    (h₂ : J.map (lift (𝟙 R) q₂) ≫ f = J.map q₃ ≫ J.map coprod.inl) :
    caseWithContext J ent (J.map (snd R B)) (contextualLoop J f) = J.map q₃ :=
  dispatch_two_proof J ent f q₁ q₂ q₃ hent h₁ h₂

end Unfold

variable {τ : Type u₃} [TypeFormers τ] (M : TypeModel τ V)

theorem dispatcher_eq : dispatcher J M (τ := τ) = residual J M := dispatcher_eq_proof J M

variable {Φ : Type} [HasTy Φ τ] [InstructionModel J M Φ]

theorem residual_denotes : RegionDenotes J M (residual_typed (Φ := Φ) (τ := τ)) (residual J M) :=
  residual_denotes_proof J M

theorem loopT_denotes : RegionDenotes J M (loopT_typed (Φ := Φ) (τ := τ)) (residual J M) :=
  loopT_denotes_proof J M

theorem residual_unique {f : J.obj (ctxObj M ([] : VCtx τ)) ⟶ J.obj (labelObj M [Silmaril.unit])}
    (d : RegionDenotes J M (residual_typed (Φ := Φ) (τ := τ)) f) : f = residual J M :=
  residual_unique_proof J M d

theorem loopT_unique (hinj : CoprodInjective τ)
    {f : J.obj (ctxObj M ([] : VCtx τ)) ⟶ J.obj (labelObj M [Silmaril.unit])}
    (d : RegionDenotes J M (loopT_typed (Φ := Φ) (τ := τ)) f) : f = residual J M :=
  loopT_unique_proof J M hinj d

theorem denoteRegion_residual : denoteRegion J M (residual_typed (Φ := Φ) (τ := τ)) = residual J M :=
  residual_unique J M (denoteRegion_spec J M _)

theorem denoteRegion_loopT (hinj : CoprodInjective τ) :
    denoteRegion J M (loopT_typed (Φ := Φ) (τ := τ)) = residual J M :=
  loopT_unique J M hinj (denoteRegion_spec J M _)

theorem denoteRegion_loopT_eq_residual (hinj : CoprodInjective τ) :
    denoteRegion J M (loopT_typed (Φ := Φ) (τ := τ)) = denoteRegion J M (residual_typed (Φ := Φ) (τ := τ)) :=
  (denoteRegion_loopT J M hinj).trans (denoteRegion_residual J M).symm

theorem denoteRegion_loopT_of_coherent [RegionTypingCoherent (Φ := Φ) J M] :
    denoteRegion J M (loopT_typed (Φ := Φ) (τ := τ)) = residual J M :=
  (RegionDenotes.eq_denote J M (loopT_denotes J M)).symm

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic
