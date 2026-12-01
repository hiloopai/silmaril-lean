module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Witness.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Witness.Cardinal.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Term.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackTerm

/-! # Per-witness readback of terms, branches and CFG-free regions

In the chosen model of a presentation with the distributor fact and the five
opt-in rules of the final `WithBinaryLetReturn` closure, every exact witness
of a returned term reads back to the packed return, at arbitrary type
formers, every capture and the singleton exit. The proof is an induction on
the exact term witness. Each former is rewritten by its existing presented
equation to unary or binary let over a region that reads only the newest
capture, or to region case. The chosen product and coproduct comparisons are
identities or the literal injections, the chosen pairing and associator are
literal regions, and the chosen case dispatch on a record is the literal
distributor followed by the exact copair. A branch to any exit of any
ordered exit list reads back from its argument. Hence every exact witness of
every CFG-free region reads back, and two such witnesses are equal.

No typing coherence, free-code, generation or abstract readback premise is
used. Nested CFG witnesses are the remaining case.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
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
  Paper.Extension.Singleton.guardedIteration Paper.Extension.Singleton.guardedElgot

include d in
/-- A branch to an arbitrary exit of an arbitrary ordered exit list reads back
from the return of its argument. -/
theorem regionReadback_br {Γ : VCtx τ} {L : LCtx τ} {ℓ : Nat} {D : τ} {a : Tm Φ}
    (hi : At L ℓ D) (ha : Tm.HasType Γ a D) {fa : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj D)}
    (ra : RegionReadback p (HasType.br (L := [D]) (ℓ := 0) rfl ha) (fa ≫ (inc).map (labelInject (M) 0 rfl))) :
    RegionReadback p (HasType.br hi ha) (fa ≫ (inc).map (labelInject (M) ℓ hi)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackTerm.regionReadback_br p d hi ha ra

variable (includeSum : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
    WithPairReturns.WithBinaryLetBind.WithSumSequencing.Step Δ r s K → p.Eqv Δ r s K)
  (includeBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, BinaryLetBind.Step Δ r s K → p.Eqv Δ r s K)
  (includeLet₂Return : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Step Δ r s K → p.Eqv Δ r s K)
  (includePair : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Paper.WithPairReturns.Step Δ r s K → p.Eqv Δ r s K)
  (includeCaseBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Paper.WithCaseBind.Step Δ r s K → p.Eqv Δ r s K)

include d includeSum includeBind includeLet₂Return includePair includeCaseBind in
/-- Every exact term witness reads back to the packed return of the term. -/
theorem regionReadback_term {Γ : VCtx τ} {a : Tm Φ} {A : τ} {ha : Tm.HasType Γ a A}
    {f : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj A)} :
    letI := Values.Presented.valueDistributive p d
    letI := Values.Presented.strongElgotOfDistributorReturns p d
    letI := Values.Presented.instructions p
    Denotes (inc) (M) ha f →
      RegionReadback p (HasType.br (L := [A]) (ℓ := 0) rfl ha) (f ≫ (inc).map (labelInject (M) 0 rfl)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackTerm.regionReadback_term p d includeSum includeBind includeLet₂Return includePair includeCaseBind

include d includeCaseBind in
/-- Region case reads back from its scrutinee and both arms, through the
literal distributor and the exact copair. -/
theorem regionReadback_case {Γ : VCtx τ} {L : LCtx τ} {A B : τ} {e : Tm Φ} {l r : Region Φ}
    (he : Tm.HasType Γ e (Silmaril.coprod A B)) (hl : HasType (A :: Γ) l L) (hr : HasType (B :: Γ) r L)
    {fe : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj (Silmaril.coprod A B))}
    {fl : (inc).obj (ctxObj (M) (A :: Γ)) ⟶ (inc).obj (labelObj (M) L)}
    {fr : (inc).obj (ctxObj (M) (B :: Γ)) ⟶ (inc).obj (labelObj (M) L)}
    (re : RegionReadback p (HasType.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl he)
      (fe ≫ (inc).map (labelInject (M) 0 rfl)))
    (rl : RegionReadback p hl fl) (rr : RegionReadback p hr fr) :
    letI := Values.Presented.valueDistributive p d
    letI := Values.Presented.strongElgotOfDistributorReturns p d
    RegionReadback p (HasType.case he hl hr)
      (Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.caseWithContext (inc)
        (fe ≫ (inc).map ((M).coprodIso A B).hom) fl fr) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackTerm.regionReadback_case p d includeCaseBind he hl hr re rl rr

include d includeSum includeBind includeLet₂Return includePair includeCaseBind in
/-- Every exact witness of a CFG-free region reads back, at every capture and
ordered exit list. -/
theorem regionReadback_cfgFree {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} {hr : HasType Γ r L}
    {f : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj (labelObj (M) L)} (hc : WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.CfgFree r) :
    letI := Values.Presented.valueDistributive p d
    letI := Values.Presented.strongElgotOfDistributorReturns p d
    letI := Values.Presented.instructions p
    RegionDenotes (inc) (M) hr f → RegionReadback p hr f :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackTerm.regionReadback_cfgFree p d includeSum includeBind includeLet₂Return includePair includeCaseBind hc

include d includeSum includeBind includeLet₂Return includePair includeCaseBind in
/-- Any two exact witnesses of one typed CFG-free region are equal. -/
theorem cfgFree_witnesses_eq {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} {hr : HasType Γ r L}
    {f g : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj (labelObj (M) L)} (hc : WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.CfgFree r) :
    letI := Values.Presented.valueDistributive p d
    letI := Values.Presented.strongElgotOfDistributorReturns p d
    letI := Values.Presented.instructions p
    RegionDenotes (inc) (M) hr f → RegionDenotes (inc) (M) hr g → f = g :=
  fun df dg => eq_of_regionReadback p
    (regionReadback_cfgFree p d includeSum includeBind includeLet₂Return includePair includeCaseBind hc df)
    (regionReadback_cfgFree p d includeSum includeBind includeLet₂Return includePair includeCaseBind hc dg)

section BinaryLetReturn

variable (pe : ε)

set_option hygiene false in
local notation "P" => WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.presentation (τ := τ) (Φ := Φ) pe
set_option hygiene false in
local notation "dP" => Cardinal.binaryLetReturn_distributorReturns (τ := τ) (Φ := Φ) pe

/-- In the chosen model of the final closure, every exact witness of a CFG-free
region reads back, at arbitrary type formers. -/
theorem binaryLetReturn_regionReadback_cfgFree {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} {hr : HasType Γ r L}
    {f : (Values.Presented.inclusion (P)).obj (ctxObj (Values.Presented.typeModel (P)) Γ) ⟶
      (Values.Presented.inclusion (P)).obj (labelObj (Values.Presented.typeModel (P)) L)}
    (hc : WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.CfgFree r) :
    letI := Values.Presented.valueDistributive (P) (dP)
    letI := Values.Presented.strongElgotOfDistributorReturns (P) (dP)
    letI := Values.Presented.instructions (P)
    RegionDenotes (Values.Presented.inclusion (P)) (Values.Presented.typeModel (P)) hr f →
      RegionReadback (P) hr f :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackTerm.binaryLetReturn_cfgFree pe hc

/-- In the chosen model of the final closure, the exact denotation graph is
functional on CFG-free regions, at arbitrary type formers. -/
theorem binaryLetReturn_cfgFree_witnesses_eq {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} {hr : HasType Γ r L}
    {f g : (Values.Presented.inclusion (P)).obj (ctxObj (Values.Presented.typeModel (P)) Γ) ⟶
      (Values.Presented.inclusion (P)).obj (labelObj (Values.Presented.typeModel (P)) L)}
    (hc : WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.CfgFree r) :
    letI := Values.Presented.valueDistributive (P) (dP)
    letI := Values.Presented.strongElgotOfDistributorReturns (P) (dP)
    letI := Values.Presented.instructions (P)
    RegionDenotes (Values.Presented.inclusion (P)) (Values.Presented.typeModel (P)) hr f →
      RegionDenotes (Values.Presented.inclusion (P)) (Values.Presented.typeModel (P)) hr g → f = g :=
  fun df dg => eq_of_regionReadback (P) (binaryLetReturn_regionReadback_cfgFree pe hc df)
    (binaryLetReturn_regionReadback_cfgFree pe hc dg)

end BinaryLetReturn

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback
