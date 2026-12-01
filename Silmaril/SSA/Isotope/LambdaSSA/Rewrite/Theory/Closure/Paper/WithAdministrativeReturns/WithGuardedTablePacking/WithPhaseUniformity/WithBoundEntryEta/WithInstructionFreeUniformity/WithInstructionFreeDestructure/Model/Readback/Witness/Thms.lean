module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Witness.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadback

/-! # Per-witness readback through unary and binary let

Over arbitrary type formers, the decomposition chosen by a `let₂` witness
can differ between derivations: the scrutinee code `A × B` may also be
`A' × B'`. In the chosen model of every presentation with the distributor
fact, readback of the scrutinee and body witnesses gives readback of the
`let₂` witness, whatever the decomposition. The packed arrow on the
right-hand side depends only on the region, so witnesses through different
decompositions are equal once their subwitnesses read back. The same holds
for unary `let₁`. The steps use `pack_let₂` and `pack_let`, the chosen
diagonal, the inverse associator and the exit tag, with no typing coherence,
free-code or generation hypothesis.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton (packedBoundArrow)
open Semantics.Categorical

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] {pe : ε} (p : WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe)
  (d : Values.Presented.DistributorReturns p)

set_option hygiene false in
local notation "inc" => Values.Presented.inclusion p
set_option hygiene false in
local notation "M" => Values.Presented.typeModel p

attribute [local instance] Values.Presented.valueCartesian Values.Presented.valueHasFiniteCoproducts
  Values.Presented.valueBraided
local instance : Fact (Paper.Extension.Singleton.StructuralValues.IncludesUnitEta p.Eqv) := ⟨p.includesUnitEta⟩
attribute [local instance] Paper.Extension.Singleton.StructuralValues.computationPremonoidal
  Paper.Extension.Singleton.StructuralValues.computationSymmetric
  Paper.Extension.Singleton.StructuralValues.computationDistributive

/-- Two witnesses with readback at the same typed region are equal. -/
theorem eq_of_regionReadback {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} {hr : HasType Γ r L}
    {f g : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj (labelObj (M) L)}
    (hf : RegionReadback p hr f) (hg : RegionReadback p hr g) : f = g :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadback.eq_of_regionReadback p hf hg

/-- Readback is closed under unary let, at every capture and ordered exit list. -/
theorem regionReadback_let₁ {Γ : VCtx τ} {L : LCtx τ} {A : τ} {a : Tm Φ} {r : Region Φ}
    (ha : Tm.HasType Γ a A) (hr : HasType (A :: Γ) r L)
    {fa : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj A)}
    {fr : (inc).obj (ctxObj (M) (A :: Γ)) ⟶ (inc).obj (labelObj (M) L)}
    (ra : RegionReadback p (HasType.br (L := [A]) (ℓ := 0) rfl ha) (fa ≫ (inc).map (labelInject (M) 0 rfl)))
    (rr : RegionReadback p hr fr) :
    letI := Values.Presented.valueDistributive p d
    letI := Values.Presented.strongElgotOfDistributorReturns p d
    RegionReadback p (HasType.let₁ ha hr)
      (Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind (inc) fa fr) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadback.regionReadback_let₁ p d ha hr ra rr

variable (includeBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, BinaryLetBind.Step Δ r s K → p.Eqv Δ r s K)

include includeBind in
/-- Readback is closed under binary let at any product decomposition of the
scrutinee, at every capture and ordered exit list. -/
theorem regionReadback_let₂ {Γ : VCtx τ} {L : LCtx τ} {A B : τ} {a : Tm Φ} {r : Region Φ}
    (ha : Tm.HasType Γ a (Silmaril.product A B)) (hr : HasType (B :: A :: Γ) r L)
    {fa : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj (Silmaril.product A B))}
    {fr : (inc).obj (ctxObj (M) (B :: A :: Γ)) ⟶ (inc).obj (labelObj (M) L)}
    (ra : RegionReadback p (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl ha)
      (fa ≫ (inc).map (labelInject (M) 0 rfl)))
    (rr : RegionReadback p hr fr) :
    letI := Values.Presented.valueDistributive p d
    letI := Values.Presented.strongElgotOfDistributorReturns p d
    RegionReadback p (HasType.let₂ ha hr)
      (Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind (inc) fa
        ((inc).map ((𝟙 _) ⊗ₘ ((M).productIso A B).hom) ≫ (inc).map (ctxPairIso (M) Γ A B).hom ≫ fr)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadback.regionReadback_let₂ p d includeBind ha hr ra rr

include includeBind in
/-- Two `let₂` witnesses through possibly different decompositions
`A × B` and `A' × B'` of the scrutinee code are equal when their
scrutinee and body witnesses read back. -/
theorem let₂_witnesses_eq {Γ : VCtx τ} {L : LCtx τ} {A B A' B' : τ} {a : Tm Φ} {r : Region Φ}
    (ha : Tm.HasType Γ a (Silmaril.product A B)) (hr : HasType (B :: A :: Γ) r L)
    (ha' : Tm.HasType Γ a (Silmaril.product A' B')) (hr' : HasType (B' :: A' :: Γ) r L)
    {fa : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj (Silmaril.product A B))}
    {fr : (inc).obj (ctxObj (M) (B :: A :: Γ)) ⟶ (inc).obj (labelObj (M) L)}
    {fa' : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj (Silmaril.product A' B'))}
    {fr' : (inc).obj (ctxObj (M) (B' :: A' :: Γ)) ⟶ (inc).obj (labelObj (M) L)}
    (ra : RegionReadback p (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl ha)
      (fa ≫ (inc).map (labelInject (M) 0 rfl)))
    (rr : RegionReadback p hr fr)
    (ra' : RegionReadback p (HasType.br (L := [Silmaril.product A' B']) (ℓ := 0) rfl ha')
      (fa' ≫ (inc).map (labelInject (M) 0 rfl)))
    (rr' : RegionReadback p hr' fr') :
    letI := Values.Presented.valueDistributive p d
    letI := Values.Presented.strongElgotOfDistributorReturns p d
    Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind (inc) fa
        ((inc).map ((𝟙 _) ⊗ₘ ((M).productIso A B).hom) ≫ (inc).map (ctxPairIso (M) Γ A B).hom ≫ fr) =
      Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind (inc) fa'
        ((inc).map ((𝟙 _) ⊗ₘ ((M).productIso A' B').hom) ≫ (inc).map (ctxPairIso (M) Γ A' B').hom ≫ fr') :=
  eq_of_regionReadback p (regionReadback_let₂ p d includeBind ha hr ra rr)
    (regionReadback_let₂ p d includeBind ha' hr' ra' rr')

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback
