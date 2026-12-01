module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay.Defs

/-! # Run equality in every admissible choice model

- `ChoiceTotal pe ch`: the choice answers every declared-pure call outside
  the product fragment. Such a choice model is admissible: every
  declared-pure primitive acts as a function.
- `ChoiceRuns pe d e`: in every admissible choice model, `d` and `e` run
  alike at every separated environment, where atom slots carry pairwise
  distinct codes. The choice is fixed before the run. Every request inside
  the run may return any reply, and that model answers every pure query
  reached after the reply.

Validity implies `ChoiceRuns`. A shared effectful request head can be
cancelled from `ChoiceRuns` at every reply, so it is the premise used for
continuations after a request.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- The choice answers every declared-pure call outside the product
fragment. -/
def ChoiceTotal (pe : ε) (ch : Choice α Φ) : Prop :=
  ∀ f, IsPure pe f → ¬ ProdTy (instrTrg (τ := Ty α) f) → ∀ c, ∃ V, ch f c = some V

/-- Equal runs in every admissible choice model at every separated
environment. -/
def ChoiceRuns (pe : ε) {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A) : Prop :=
  ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : Isotope.Semantics.BoundEnv (CVal α Φ) β,
    Separated ρ → mrun (choiceModel pe ch) d ρ = mrun (choiceModel pe ch) e ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
