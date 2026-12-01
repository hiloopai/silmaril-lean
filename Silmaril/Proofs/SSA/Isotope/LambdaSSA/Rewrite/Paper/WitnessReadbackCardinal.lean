module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Witness.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.Cardinal.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.ProductLet.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Tensor.Coherence.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadback
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairTermClosure
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Defs

/-! # Every chosen-model witness of the cardinal swap is the braid class -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackCardinal

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented
open Silmaril.Isotope.LambdaSSA.Semantics.Categorical
open Silmaril.Isotope.LambdaSSA.Semantics.Categorical.Cardinal (Card code swapTerm swapTerm_typed_two_two)
open Silmaril.Isotope.LetIter.Semantics.Categorical (extend_map pair_maps_eq_map_lift)

set_option backward.isDefEq.respectTransparency false

section Lookup
variable {V : Type*} [Category V] [CartesianMonoidalCategory V] [HasFiniteCoproducts V]
  {τ : Type*} [TypeFormers τ] (M : Silmaril.Isotope.LetIter.Semantics.Categorical.TypeModel τ V)

theorem lookup_zero {Γ : VCtx τ} {A' A : τ} (h : At (A' :: Γ) 0 A) :
    lookup M 0 h = CartesianMonoidalCategory.snd _ _ ≫ eqToHom (congrArg M.obj (Option.some.inj h)) := by
  have e : A' = A := Option.some.inj h
  subst e
  simp only [eqToHom_refl, Category.comp_id]
  rfl

theorem lookup_succ {Γ : VCtx τ} {A' A : τ} {i : Nat} (h : At (A' :: Γ) (i + 1) A) :
    lookup M (i + 1) h = CartesianMonoidalCategory.fst _ _ ≫ lookup M (Γ := Γ) i h := rfl
end Lookup

section Generic
variable {V : Type*} {C : Type*} [Category V] [Category C] [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C] [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C] (J : V ⥤ C) [DistributiveFreydCategory J]
  {τ : Type*} [TypeFormers τ] (M : Silmaril.Isotope.LetIter.Semantics.Categorical.TypeModel τ V)
  {Ψ : Type*} [HasTy Ψ τ] [Silmaril.Isotope.LetIter.Semantics.Categorical.InstructionModel J M Ψ]

theorem var_readback {Γ : VCtx τ} {i : Nat} {A : τ} {h : Tm.HasType Γ (.var i : Tm Ψ) A}
    {f} (d : Denotes J M h f) : ∃ hi : At Γ i A, f = J.map (lookup M i hi) := by
  cases d with
  | var hi => exact ⟨hi, rfl⟩

theorem pair_readback {Γ : VCtx τ} {a b : Tm Ψ} {D : τ} {h : Tm.HasType Γ (.pair a b) D}
    {f} (d : Denotes J M h f) : ∃ (A B : τ) (hD : D = Silmaril.product A B) (ha : Tm.HasType Γ a A)
      (hb : Tm.HasType Γ b B) (fa : J.obj (ctxObj M Γ) ⟶ J.obj (M.obj A)) (fb : J.obj (ctxObj M Γ) ⟶ J.obj (M.obj B)),
      Denotes J M ha fa ∧ Denotes J M hb fb ∧
        f = Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.pair J fa fb ≫
          J.map ((M.productIso _ _).inv ≫ eqToHom (congrArg M.obj hD.symm)) := by
  cases d with
  | pair da db => exact ⟨_, _, rfl, _, _, _, _, da, db, by simp⟩

theorem swap_formula {Γ : VCtx τ} {A B C : τ} (hi : At Γ 0 (Silmaril.product A B))
    (h0 : At (B :: A :: Γ) 0 B) (h1 : At (B :: A :: Γ) 1 A) (hD : C = Silmaril.product B A) :
    bindProduct J M (J.map (lookup M 0 hi))
        (Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.pair J (J.map (lookup M 0 h0))
          (J.map (lookup M 1 h1)) ≫ J.map ((M.productIso B A).inv ≫ eqToHom (congrArg M.obj hD.symm))) =
      J.map (lookup M 0 hi ≫ (M.productIso A B).hom ≫
        CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd _ _) (CartesianMonoidalCategory.fst _ _) ≫
          (M.productIso B A).inv ≫ eqToHom (congrArg M.obj hD.symm)) := by
  simp only [bindProduct, Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind, extend_map,
    pair_maps_eq_map_lift, ← CategoryTheory.Functor.map_comp]
  congr 1
  have key : CartesianMonoidalCategory.lift (𝟙 _) (lookup M 0 hi) ≫ ((𝟙 _) ⊗ₘ (M.productIso A B).hom) ≫
      (ctxPairIso M Γ A B).hom ≫ CartesianMonoidalCategory.lift (lookup M 0 h0) (lookup M 1 h1) =
      lookup M 0 hi ≫ (M.productIso A B).hom ≫
        CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd _ _) (CartesianMonoidalCategory.fst _ _) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [ctxPairIso, lookup_zero, lookup_succ, ctxObj, CartesianMonoidalCategory.associator_inv_snd,
        CartesianMonoidalCategory.associator_inv_fst_snd]
  have key' := key =≫ ((M.productIso B A).inv ≫ eqToHom (congrArg M.obj hD.symm))
  simpa only [Category.assoc] using key'

end Generic

variable {ε : Type} [HasEff Empty ε] {pe : ε}
  (p : Presentation (τ := Card) (Φ := Empty) pe) (d : DistributorReturns p)

attribute [local instance] valueCartesian valueHasFiniteCoproducts valueBraided
local instance : Fact (Paper.Extension.Singleton.StructuralValues.IncludesUnitEta p.Eqv) := ⟨p.includesUnitEta⟩
attribute [local instance] Paper.Extension.Singleton.StructuralValues.computationPremonoidal
  Paper.Extension.Singleton.StructuralValues.computationSymmetric
  Paper.Extension.Singleton.StructuralValues.computationDistributive
  Paper.Extension.Singleton.guardedIteration Paper.Extension.Singleton.guardedElgot

theorem inc_map_swap (X Y : ValueCategory p) :
    (inclusion p).map (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd X Y)
      (CartesianMonoidalCategory.fst X Y)) =
      (Paper.Extension.Singleton.projection p.Eqv).map
        (Paper.TypeCategory.braid (Φ := Empty) (show Card from X.obj.as) (show Card from Y.obj.as)) := by
  rw [Paper.TypeCategory.braid_eq_pair, Paper.Extension.Singleton.map_pairArrows,
    Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadback.inc_map_lift]
  rfl

theorem ofRegion_cast {X Y X' Y' : Card} (hX : X' = X) (hY : Y = Y') {r : Region Empty}
    (h : ValueBranches [X] r [Y]) (h' : ValueBranches [X'] r [Y']) :
    eqToHom (congrArg (Paper.Extension.Singleton.ofType p.Eqv) hX) ≫
      (Paper.Extension.Singleton.projection p.Eqv).map (Paper.TypeCategory.ofRegion h) ≫
        eqToHom (congrArg (Paper.Extension.Singleton.ofType p.Eqv) hY) =
      (Paper.Extension.Singleton.projection p.Eqv).map (Paper.TypeCategory.ofRegion h') := by
  subst hX hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

theorem swap_witness_eq {f} :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    letI := instructions p
    Denotes (inclusion p) (typeModel p) swapTerm_typed_two_two f →
      f = (inclusion p).map (CartesianMonoidalCategory.snd _ _) ≫
        (Paper.Extension.Singleton.projection p.Eqv).map
          (Paper.TypeCategory.ofRegion (Paper.TypeCategory.braidBranches (Φ := Empty) (code 2) (code 2))) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  let := instructions p
  intro df
  obtain ⟨A, B, hv, hb, v, body, dv, db, rfl⟩ := Denotes.let₂_readback _ _ df
  obtain ⟨hi, rfl⟩ := var_readback _ _ dv
  obtain ⟨A', B', hD, ha', hb', fa, fb, da, dbb, rfl⟩ := pair_readback _ _ db
  obtain ⟨h0, rfl⟩ := var_readback _ _ da
  obtain ⟨h1, rfl⟩ := var_readback _ _ dbb
  have e0 : B = A' := Option.some.inj h0
  have e1 : A = B' := Option.some.inj h1
  subst e0 e1
  rw [swap_formula (inclusion p) (typeModel p) hi h0 h1 hD, lookup_zero]
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc]
  rw [inc_map_swap]
  have hA : ((typeModel p).productIso A B).hom = 𝟙 _ := rfl
  have hB : ((typeModel p).productIso B A).inv = 𝟙 _ := rfl
  rw [hA, hB]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  congr 1
  exact ofRegion_cast p (Option.some.inj hi) hD.symm _ _

theorem swap_witnesses_eq {f g} :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    letI := instructions p
    Denotes (inclusion p) (typeModel p) swapTerm_typed_two_two f →
      Denotes (inclusion p) (typeModel p) swapTerm_typed_two_two g → f = g := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  let := instructions p
  intro df dg
  exact (swap_witness_eq p d df).trans (swap_witness_eq p d dg).symm

section BinaryLetReturn

open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn (presentation)

theorem binaryLetReturn_distributorReturns {τ : Type*} [TypeFormers τ] {Φ : Type*} [HasTy Φ τ]
    {ε : Type*} [HasEff Φ ε] (pe : ε) : DistributorReturns (presentation (τ := τ) (Φ := Φ) pe) :=
  Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairTermClosure.distributorReturns pe

end BinaryLetReturn

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackCardinal
