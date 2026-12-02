module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Model.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Categorical.Realization.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Dispatcher.Singleton.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Composition.LetCase.Handled.Institution.Categorical.Ranked.Atoms.Coherence.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Composition.LetCase.Handled.Institution.Categorical.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Thms

/-! # Proofs for outward ΛSSA validity with declared-pure primitives -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits Silmaril.Elgot
open LambdaSSA.Semantics.Categorical (denoteRegion RegionTypingCoherent labelInject singletonLabelPayload)
open LambdaSSA.Semantics.Categorical.SingletonDispatcher (labelInject_payload)
open LetIter.Semantics.Categorical (TypeModel InstructionModel TypingCoherent ofTypeModel ofInstructionModel
  typingCoherent_ofType)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs Choice ChoiceTotal ChoiceRuns choiceModel mrun PureSum)
open LetCase.Structural.Reply (Γ₀)
open scoped MonoidalCategory

set_option backward.isDefEq.respectTransparency false

section Model

universe u v u₁ u₂ v₁ v₂

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J] (M : TypeModel τ V) [InstructionModel J M Φ]
  [RegionTypingCoherent (Φ := Φ) J M]

/-- In one model, equal native endpoint arrows are exactly equal LetCase
arrows of any exact code witnesses. -/
theorem denote_eq_iff_code_proof {n : Nat} {β : BoundCtx τ n} {A : τ} (p q : Endpoint Φ β A)
    (c d : Code Φ β A) (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region) :
    denoteRegion J M p.typed = denoteRegion J M q.typed ↔
      LetCase.Semantics.Categorical.denote J M c.toLetCase.2 =
        LetCase.Semantics.Categorical.denote J M d.toLetCase.2 := by
  rw [Endpoint.denote_code J M p c hc, Endpoint.denote_code J M q d hd]
  have := Acyclic.contextMap_isIso M β
  constructor
  · intro eq
    have out := congrArg (fun f => f ≫ J.map (singletonLabelPayload M A)) eq
    simp only [Category.assoc, ← J.map_comp, labelInject_payload, J.map_id, Category.comp_id] at out
    exact (cancel_epi (J.map (Acyclic.contextMap M β))).mp out
  · intro eq
    rw [eq]

end Model

section Bridge

variable {α Φ : Type} [HasTy Φ (Ty α)] {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α}

/-- **Soundness.** Repaired validity of the compiled LetCase gives validity
of the native endpoints, at any purity test. -/
theorem validAt_of_code_proof {ε : Type} [HasEff Φ ε] {pe : ε} (p q : Endpoint Φ β A) (c d : Code Φ β A)
    (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region)
    (h : LetCase.Structural.Finite.Stop.Pure.ValidAt pe c.toLetCase.2 d.toLetCase.2) : p.ValidAt pe q := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ _ coh shared pure
  have e := h J M coh shared pure
  rw [denote_caseIter, denote_caseIter] at e
  exact (denote_eq_iff_code_proof J M p q c d hc hd).mpr e

/-- **Reflection to runs.** At the purity test `⊥`, native endpoint validity
gives equal runs of the compiled LetCase in every admissible choice model:
each such model is a coherent Kleisli model of the class. -/
theorem choiceRuns_of_validAt_proof [HasEff Φ Bool] (p q : Endpoint Φ β A) (c d : Code Φ β A)
    (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region) (h : p.ValidAt false q) :
    ChoiceRuns false c.toLetCase.2 d.toLetCase.2 := by
  intro ch htot ρ _
  classical
  let Mc := choiceModel (α := α) (Φ := Φ) false ch
  have hpure := LetCase.Structural.Finite.Stop.PureAtom.SumPayload.choice_pure (pe := false) htot
  let := ofInstructionModel (CVal α Φ) Mc
  let _ : RegionTypingCoherent (Φ := Φ) (Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α Φ)))
      (ofTypeModel (CVal α Φ)) :=
    Positional.Capture.Composition.Handled.Institution.kleisli_region_coherent (fun _ : α => LetCase.Structural.Finite.Stop.PureAtom.Code Φ) Mc
      (fun f hf => hpure f hf) (fun {X} => (Silmaril.Semantics.NondeterministicTrace.Tagged.ofOutcomes ∅ : CObs α Φ X))
  have e := h (Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α Φ))) (ofTypeModel (CVal α Φ))
    (typingCoherent_ofType (ν := Empty) (fun _ : α => LetCase.Structural.Finite.Stop.PureAtom.Code Φ) Mc) (fun _ _ => ⟨rfl, rfl⟩)
    (fun f hf => by
      refine ⟨TypeCat.ofHom (hpure f hf).choose, ?_⟩
      apply Kleisli.hom_ext
      apply ConcreteCategory.coe_ext
      funext x
      change Mc.eval f x = pure _
      exact (hpure f hf).choose_spec x)
  rw [denote_eq_iff_code_proof _ _ p q c d hc hd, ← denote_caseIter, ← denote_caseIter] at e
  have runs := Positional.Capture.Composition.Handled.Institution.denote_eq_of_arrow_eq
    (fun _ : α => LetCase.Structural.Finite.Stop.PureAtom.Code Φ) Mc _ _ e ρ
  simpa only [Morphism.CaseIter.denote_derivation, mrun] using runs

end Bridge

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
