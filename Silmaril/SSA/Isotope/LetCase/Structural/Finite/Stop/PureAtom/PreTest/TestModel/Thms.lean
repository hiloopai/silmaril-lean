module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.TraceModel.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Valid

/-! # The test models as ordered models

For each answer function `δ` on atom codes, the test model `testModel δ` is a
Kleisli model of the tagged trace monad (`CObs`), ordered by inclusion of
outcomes (`traceHomPreorder`, `traceLaws`). These are the models in which the
readback of `PreTest` evaluates, exposed for comparisons at other endpoints
(for instance native λSSA regions):

- `testModel_coherent`, `testModel_pure`, `testModel_sound`: the hypotheses of
  ordered strong Elgot validity at `TEff.pure` for the test theory `tTheory`
  (typing coherence, declared-pure primitives as value maps, the label laws);
- `trun_le_of_testArrow`: an inequality of the test model's arrows of two
  derivations includes their runs `trun δ` at every valuation.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open CategoryTheory
open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open LetIter.Semantics.Categorical (TypeModel InstructionModel TypingCoherent ofTypeModel ofInstructionModel
  denote)
open LetIter.Semantics.Categorical.Ordered.TraceModel (traceHomPreorder)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (TSig G gsrc gtrg K P src trg a₀)))
local notation "MT" => ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))

/-- The test model is typing-coherent. -/
theorem testModel_coherent (δ : Code Σ' → Bool) :
    letI := ofInstructionModel (CVal α Σ') (testModel δ)
    TypingCoherent (ν := Empty) JT MT Σ' :=
  PreTestProofs.tag_coherent δ

/-- In the test model, the test and the generators are value maps. -/
theorem testModel_pure (δ : Code Σ' → Bool) :
    letI := ofInstructionModel (CVal α Σ') (testModel δ)
    ∀ f : Σ', IsPure TEff.pure f → ∃ p : (MT).obj (instrSrc f) ⟶ (MT).obj (instrTrg f),
      InstructionModel.denote (J := JT) (M := MT) f = (JT).map p :=
  PreTestProofs.tag_pureInstr δ

/-- The test model satisfies every law of the ordered test theory. -/
theorem testModel_sound (δ : Code Σ' → Bool) :
    letI := ofInstructionModel (CVal α Σ') (testModel δ)
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : LetIter.LocallyNameless.Tm Empty Σ' m} {B : Ty α},
      Ordered.embedTheory tTheory γ x y B →
      ∀ (dx : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ x B)
        (dy : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ y B), denote JT MT dx ≤ denote JT MT dy :=
  PreTestProofs.tag_sound δ

/-- **An inequality of the test model's arrows includes the runs.** -/
theorem trun_le_of_testArrow (δ : Code Σ' → Bool) {n : Nat} {β : BoundCtx (Ty α) n}
    {t u : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (hle : letI := ofInstructionModel (CVal α Σ') (testModel δ)
      denote JT MT (Morphism.CaseIter.derivation d) ≤ denote JT MT (Morphism.CaseIter.derivation e))
    (ρ : BoundEnv (CVal α Σ') β) : Tagged.outcomes (trun δ d ρ) ⊆ Tagged.outcomes (trun δ e ρ) :=
  PreTestProofs.trun_le_of_arrow δ d e hle ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest
