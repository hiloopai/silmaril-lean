module

public import Silmaril.Logic.Isabelle.HOL.Native.Rules
import Silmaril.Proofs.Logic.Isabelle.HOL.Native.Operations

public section

namespace Silmaril.Logic.Isabelle.HOL.Native.Proofs

open CategoryTheory HOLLight
open Institution.Metatheory (HolSig)

universe u

variable {S : HolSig}

theorem expand_models (M : Model.{u} S.sig) :
    Discrete.mk (expand M) ∈ (Pure.room S).modelsOf (theory.obj S) := by
  rintro ⟨p, hp⟩ (h | h)
  · exact Isabelle.HOL.expand_models M _ h
  change Rule p at h
  cases h with
  | ext A B =>
    apply ((extQuote (S := S) hp.1.1 hp.1.2).valid_iff M).mpr
    intro ρ ν π f g eq
    exact (Carrier.truth_eq _ _).mpr (funext fun x => (Carrier.truth_eq _ _).mp (eq x))
  | theEqTrivial A =>
    apply ((theEqQuote (S := S) hp.1).valid_iff M).mpr
    intro ρ ν π x
    exact Carrier.choose_spec (fun y => Carrier.eq (Value M ρ A) y x)
      ((Carrier.truth_eq _ _).mpr rfl)
  | trueOrFalse =>
    apply ((casesQuote S).valid_iff M).mpr
    intro ρ ν π p
    rw [Carrier.truth_disj, Carrier.truth_eq, Carrier.truth_eq]
    exact (Classical.em (Carrier.Truth p)).imp (Carrier.eq_truth_iff p).mpr (eq_false p).mpr
  | someI A =>
    apply ((someQuote (S := S) hp.1.1).valid_iff M).mpr
    exact fun _ _ _ p _ => Carrier.choose_spec p

end Silmaril.Logic.Isabelle.HOL.Native.Proofs
