module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Cyclic.Certified.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Unfold.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Region.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Thms

/-! # Proofs: a finite unfolding certificate for the compiled bounded cycle -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic

open LetIter.LocallyNameless (HasType Pure)
open LetIter.LocallyNameless renaming Equiv → IEquiv
open LambdaSSA.Region (packedExitType)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε)

local notation "G0" => (Ctx.nil : Ctx Empty (Ty α))
local notation "U" => (Silmaril.unit : Ty α)
local notation "T" => (Silmaril.coprod (Silmaril.unit : Ty α) Silmaril.unit)
local notation "S" => (Silmaril.coprod (Silmaril.coprod (Silmaril.unit : Ty α) Silmaril.unit) Silmaril.empty)
local notation "X" => (Silmaril.coprod (Silmaril.unit : Ty α) Silmaril.empty)
local notation "Y" => (Silmaril.coprod (Silmaril.coprod (Silmaril.unit : Ty α) Silmaril.empty)
  (Silmaril.coprod (Silmaril.coprod (Silmaril.unit : Ty α) Silmaril.unit) Silmaril.empty))

namespace Cert

/-- The compiled row code. -/
abbrev cd (m : Nat) : LetIter.LocallyNameless.Tm Empty Φ (m + 1) :=
  .case (.bv 0) (.inr (.inl (.inr .unit))) (.inl (.inl .unit))

/-- The compiled loop body: dispatch on the packed state. -/
abbrev bd (m : Nat) : LetIter.LocallyNameless.Tm Empty Φ (m + 1) :=
  .case (.bv 0) (cd (Φ := Φ) (m + 1)) (.abort (.bv 0))

omit [HasTy Φ (Ty α)] in
theorem graphTm_eq [HasTy Φ (Ty α)] :
    graphTm (loopT Φ) (rowTypes α) =
      .case (.inr (.inl (.inl .unit))) (.bv 0) (.iter (.bv 0) (bd (Φ := Φ) 1)) := rfl

theorem cdT {m : Nat} {β : BoundCtx (Ty α) m} : HasType Φ G0 (β.snoc T) (cd (Φ := Φ) m) Y :=
  .case .bv (.inr (.inl (.inr .unit))) (.inl (.inl .unit))

theorem bdT {m : Nat} {β : BoundCtx (Ty α) m} : HasType Φ G0 (β.snoc S) (bd (Φ := Φ) m) Y :=
  .case .bv cdT (.abort .bv)

theorem iterT : HasType Φ G0 ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc S)
    (.iter (.bv 0) (bd (Φ := Φ) 1)) X :=
  .iter .bv bdT

theorem exitT : HasType Φ G0 ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc X) (.bv 0) X := .bv

/-- One fixpoint unfolding at a known pure state. -/
theorem step (v : LetIter.LocallyNameless.Tm Empty Φ 0) (hv : HasType Φ G0 .nil v S) (pv : Pure pe v) :
    IEquiv pe G0 .nil (.iter v (bd (Φ := Φ) 0))
      (.case (.case v (cd (Φ := Φ) 0) (.abort (.bv 0))) (.bv 0) (.iter (.bv 0) (bd (Φ := Φ) 1))) X :=
  (IEquiv.fixpoint hv bdT).trans
    (IEquiv.letBeta pv hv (.case bdT .bv (.iter .bv bdT.underBinder.underBinder)))

/-- **Certificate**: the compiled `loopT` equals its residual `inl ()` by two
native fixpoint unfoldings and case/let reductions. -/
theorem cert :
    IEquiv pe G0 .nil (graphTm (loopT Φ) (rowTypes α)) (Morphism.CaseIter.embed (residualTm (Φ := Φ)))
      (packedExitType (List.ofFn (exitTypes α))) := by
  have c₀ : IEquiv pe G0 .nil (.case (.inr (.inl (.inl .unit))) (.bv 0) (.iter (.bv 0) (bd (Φ := Φ) 1)))
      (.iter (.inl (.inl .unit)) (bd (Φ := Φ) 0)) X :=
    (IEquiv.caseBetaR (A := X) (.inl (.inl .unit)) exitT iterT).trans
      (IEquiv.letBeta (.inl (.inl .unit)) (.inl (.inl .unit)) iterT)
  have s₁ : IEquiv pe G0 .nil (.case (.inl (.inl .unit)) (cd (Φ := Φ) 0) (.abort (.bv 0)))
      (.inr (.inl (.inr .unit))) Y :=
    (IEquiv.caseBetaL (B := Silmaril.empty) (.inl .unit) cdT (.abort .bv)).trans
      ((IEquiv.letBeta (.inl .unit) (.inl .unit) cdT).trans
        ((IEquiv.caseBetaL (B := U) .unit (.inr (.inl (.inr .unit))) (.inl (.inl .unit))).trans
          (IEquiv.letBeta .unit .unit (.inr (.inl (.inr .unit))))))
  have c₁ : IEquiv pe G0 .nil (.case (.inr (.inl (.inr .unit))) (.bv 0) (.iter (.bv 0) (bd (Φ := Φ) 1)))
      (.iter (.inl (.inr .unit)) (bd (Φ := Φ) 0)) X :=
    (IEquiv.caseBetaR (A := X) (.inl (.inr .unit)) exitT iterT).trans
      (IEquiv.letBeta (.inl (.inr .unit)) (.inl (.inr .unit)) iterT)
  have s₂ : IEquiv pe G0 .nil (.case (.inl (.inr .unit)) (cd (Φ := Φ) 0) (.abort (.bv 0)))
      (.inl (.inl .unit)) Y :=
    (IEquiv.caseBetaL (B := Silmaril.empty) (.inr .unit) cdT (.abort .bv)).trans
      ((IEquiv.letBeta (.inr .unit) (.inr .unit) cdT).trans
        ((IEquiv.caseBetaR (A := U) .unit (.inr (.inl (.inr .unit))) (.inl (.inl .unit))).trans
          (IEquiv.letBeta .unit .unit (.inl (.inl .unit)))))
  have c₂ : IEquiv pe G0 .nil (.case (.inl (.inl .unit)) (.bv 0) (.iter (.bv 0) (bd (Φ := Φ) 1)))
      (.inl .unit) X :=
    (IEquiv.caseBetaL (B := S) (.inl .unit) exitT iterT).trans (IEquiv.letEta (.inl .unit))
  exact c₀.trans ((step pe _ (.inl (.inl .unit)) (.inl (.inl .unit))).trans
    ((IEquiv.case s₁ (.refl exitT) (.refl iterT)).trans (c₁.trans
      ((step pe _ (.inl (.inr .unit)) (.inl (.inr .unit))).trans
        ((IEquiv.case s₂ (.refl exitT) (.refl iterT)).trans c₂)))))

end Cert

open LetCase.Structural.Finite.Stop.PureAtom (PureInhabited unfold_validAt_iff)
open LetIter.Semantics.Categorical.Syntactic (RepairedLocallySmallValidity)

theorem loopT_valid_proof (hpi : PureInhabited (α := α) (Φ := Φ) pe) :
    RepairedLocallySmallValidity pe (loopWitness (α := α) (Φ := Φ)).graphD
      (Positional.Iter.embedD (residualD (α := α) (Φ := Φ))) :=
  (unfold_validAt_iff hpi _ _ residualD residualD (Cert.cert pe)
    (IEquiv.refl (Morphism.CaseIter.embed_hasType residualD.toHasType))).2
    (LetCase.LocallyNameless.Refinement.refl residualD.toHasType)

open CategoryTheory CategoryTheory.Limits in
open scoped MonoidalCategory in
theorem loopT_regionDenotes_proof (hpi : PureInhabited (α := α) (Φ := Φ) pe) :
    ∀ {V C : Type 1} [Category.{0} V] [Category.{0} C]
      [CartesianMonoidalCategory V] [SymmetricCategory V]
      [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
      [HasFiniteCoproducts V] [HasFiniteCoproducts C]
      [DistributiveTensor V] [DistributivePremonoidalCategory C]
      [Iteration C] [ElgotCategory C] (J : V ⥤ C)
      [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
      (M : LetIter.Semantics.Categorical.TypeModel (Ty α) V) [LetIter.Semantics.Categorical.InstructionModel J M Φ],
      LetIter.Semantics.Categorical.TypingCoherent (ν := Empty) J M Φ →
      (∀ R₁ S₁ : V, ∃ e : J.obj R₁ ⊗ J.obj S₁ = J.obj (R₁ ⊗ S₁),
        Functor.StrongPremonoidal.tensorIso (J := J) R₁ S₁ = eqToIso e) →
      (∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
        LetIter.Semantics.Categorical.InstructionModel.denote (J := J) (M := M) f = J.map p) →
      LambdaSSA.Semantics.Categorical.RegionDenotes J M (loopWitness (α := α) (Φ := Φ)).hasType.erase
        (J.map (contextMap M (.nil : BoundCtx (Ty α) 0)) ≫
          LetIter.Semantics.Categorical.denote J M (Positional.Iter.embedD (residualD (α := α) (Φ := Φ))) ≫
          J.map (LambdaSSA.Semantics.Categorical.unpackLabel M (List.ofFn (exitTypes α)))) := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coh shared pure
  obtain ⟨e, he⟩ := shared (LambdaSSA.Semantics.Categorical.ctxObj M ([] : List (Ty α)))
    (LambdaSSA.Semantics.Categorical.ctxObj M ([] : List (Ty α)))
  have central := LetIter.Semantics.Categorical.duplicate_central_of_tensor_eqToIso J _ e he
  rw [← loopT_valid_proof pe hpi J M coh shared pure]
  exact (loopWitness (α := α) (Φ := Φ)).graphD_denotes J M central

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic
