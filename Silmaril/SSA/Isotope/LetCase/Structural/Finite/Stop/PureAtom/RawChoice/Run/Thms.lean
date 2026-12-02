module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Run.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Run

/-! # Whole-run agreement of the raw choice primitive with the choice model

- `run_cps`: by induction on the typed LetCase derivation, at encoded
  environments, the erased term bound to a raw continuation that agrees
  with a typed one on encoded typed results has exactly the outcomes of the
  choice-model run bound to the typed continuation. Requests, declared-pure
  calls (total choice), `let`, `let₂`, `case`, constructors and `abort`
  (whose argument's effects are kept; the typed `empty` result is
  impossible) are covered.
- `run_obs`: with trivial continuations, the erased term's typed finite
  histories are the run's outcomes, pending calls included.
- `choiceRuns_of_obs`: equal raw histories under every choice-induced
  primitive, at encodings of separated environments, are `ChoiceRuns`.

Unconstrained raw interpretations are not covered: only the primitives
`choicePrimitive pe ch` of total choices are used.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice

open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction (Event term)
open Silmaril.Isotope.Semantics (encodeValue BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {ch : Choice α Φ}

theorem run_cps (htot : ChoiceTotal pe ch) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n}
    {A : Ty α} (d : Derivation Φ Γ₀ β t A) (env : Env (RAtom α Φ)) (ρ : BoundEnv (CVal α Φ) β)
    (h : Agree env ρ) {B : Ty α}
    (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) → Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ)))
    (g : CVal α Φ A → CObs α Φ (CVal α Φ B)) (hk : ∀ v, obs B (k (encodeValue _ A v)) = (g v).outcomes) :
    obs B ((term (choicePrimitive pe ch) env (Morphism.CaseSSA.erase t) >>= k :
      Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ)))) =
        (mrun (choiceModel pe ch) d ρ >>= g).outcomes :=
  run_cps_proof htot d env ρ h k g hk

theorem run_obs (htot : ChoiceTotal pe ch) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (ρ : BoundEnv (CVal α Φ) β) :
    obs A (term (choicePrimitive pe ch) (encEnv ρ) (Morphism.CaseSSA.erase t)) = (mrun (choiceModel pe ch) d ρ).outcomes :=
  run_obs_proof htot d ρ

theorem choiceRuns_of_obs {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β, Separated ρ →
      obs A (term (choicePrimitive pe ch) (encEnv ρ) (Morphism.CaseSSA.erase t)) =
        obs A (term (choicePrimitive pe ch) (encEnv ρ) (Morphism.CaseSSA.erase u))) :
    ChoiceRuns pe d e :=
  choiceRuns_of_obs_proof d e h

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice
