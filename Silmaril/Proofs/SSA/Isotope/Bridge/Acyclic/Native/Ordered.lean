module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Model.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Categorical.Realization.Thms
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.Complete.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.FreeCodes.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Dispatcher.Singleton.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Ctx.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.TestModel.Thms

/-! # Proofs: ordered validity of outward ΛSSA endpoints and compiled LetCase -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open LambdaSSA.Semantics.Categorical (denoteRegion RegionTypingCoherent labelInject singletonLabelPayload)
open LambdaSSA.Semantics.Categorical.SingletonDispatcher (labelInject_payload)
open LetIter.Semantics.Categorical (TypeModel InstructionModel TypingCoherent ofTypeModel ofInstructionModel)
open LetIter.Semantics.Categorical.Ordered (Laws OrderedLocallySmallValidity)
open LetIter.Semantics.Categorical.Ordered.TraceModel (traceHomPreorder traceLaws)
open LetCase.Structural.Reply (Γ₀)
open scoped MonoidalCategory

set_option backward.isDefEq.respectTransparency false

section Model

variable {α Φ : Type} [HasTy Φ (Ty α)]
  {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J] (M : TypeModel (Ty α) V) [InstructionModel J M Φ]
  [∀ X Y : C, Preorder (X ⟶ Y)]

/-- In one ordered model, the native endpoint arrows are ordered exactly when
the LetCase arrows of any exact code witnesses are: the context comparison is
an isomorphism and the singleton exit injection has a retraction. -/
theorem denote_le_iff_code_proof (laws : Laws C) {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α}
    (p q : Endpoint Φ β A) (c d : Code Φ β A) (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region) :
    denoteRegion J M p.typed ≤ denoteRegion J M q.typed ↔
      LetCase.Semantics.Categorical.denote J M c.toLetCase.2 ≤
        LetCase.Semantics.Categorical.denote J M d.toLetCase.2 := by
  have := RegionTypingCoherent.freeCodes (Φ := Φ) J M
  rw [Endpoint.denote_code J M p c hc, Endpoint.denote_code J M q d hd]
  have := Acyclic.contextMap_isIso M β
  have back : J.map (inv (Acyclic.contextMap M β)) ≫ J.map (Acyclic.contextMap M β) = 𝟙 _ := by
    rw [← J.map_comp, IsIso.inv_hom_id, J.map_id]
  have out : J.map (labelInject M 0 (rfl : At [A] 0 A)) ≫ J.map (singletonLabelPayload M A) = 𝟙 _ := by
    rw [← J.map_comp, labelInject_payload, J.map_id]
  constructor
  · intro h
    have h' := laws.comp_mono (laws.comp_mono (le_refl (J.map (inv (Acyclic.contextMap M β)))) h)
      (le_refl (J.map (singletonLabelPayload M A)))
    simp only [Category.assoc, reassoc_of% back, out, Category.comp_id] at h'
    exact h'
  · intro h
    exact laws.comp_mono le_rfl (laws.comp_mono h le_rfl)

end Model

section Bridge

variable {α Φ : Type} [HasTy Φ (Ty α)] {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α}

/-- **Soundness.** Ordered validity of compiled exact code gives ordered
validity of the written native endpoints. -/
theorem orderedRegionValidity_of_code_proof {ε : Type} [HasEff Φ ε] {pe : ε}
    {R : LetIter.LocallyNameless.TypedRelation Empty Φ (Ty α)}
    (p q : Endpoint Φ β A) (c d : Code Φ β A) (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region)
    (h : OrderedLocallySmallValidity pe R (Morphism.CaseIter.derivation c.toLetCase.2)
      (Morphism.CaseIter.derivation d.toLetCase.2)) :
    Morphism.SSAIter.OrderedRegionValidity pe R (L := fun _ : Fin 1 => A) p.typed q.typed := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pure sound
  let _ := ord
  have e := h J M ord laws coh shared pure sound
  rw [denote_caseIter, denote_caseIter] at e
  exact (denote_le_iff_code_proof J M laws p q c d hc hd).mpr e

end Bridge

section TSig

open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)] {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (TSig G gsrc gtrg K P src trg a₀)))
local notation "MT" => ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))

/-- **Reflection to runs.** Ordered validity of the native endpoints includes
the runs of the compiled LetCase in every test model: each test model is an
ordered model of the class (its region witnesses are coherent over free type
codes), and its LetCase arrows are the runs. -/
theorem runs_of_orderedRegionValidity_proof (p q : Endpoint Σ' β A) (c d : Code Σ' β A)
    (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region)
    (h : Morphism.SSAIter.OrderedRegionValidity TEff.pure (LetCase.Ordered.embedTheory tTheory)
      (L := fun _ : Fin 1 => A) p.typed q.typed) (δ : LetCase.Structural.Finite.Stop.PureAtom.Code Σ' → Bool)
    (ρ : Silmaril.Isotope.Semantics.BoundEnv (CVal α Σ') β) :
    Silmaril.Semantics.NondeterministicTrace.Tagged.outcomes (trun δ c.toLetCase.2 ρ) ⊆
      Silmaril.Semantics.NondeterministicTrace.Tagged.outcomes (trun δ d.toLetCase.2 ρ) := by
  let _ := ofInstructionModel (CVal α Σ') (testModel δ)
  have hn := h JT MT (fun X Y => traceHomPreorder X Y) traceLaws (testModel_coherent δ)
    (fun _ _ => ⟨rfl, rfl⟩) (testModel_pure δ) (testModel_sound δ)
  have hl := (denote_le_iff_code_proof JT MT traceLaws p q c d hc hd).mp hn
  rw [← denote_caseIter, ← denote_caseIter] at hl
  exact trun_le_of_testArrow δ c.toLetCase.2 d.toLetCase.2 hl ρ

end TSig

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
