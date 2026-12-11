module

public import Silmaril.Logic.Isabelle.HOL.Quotation.Notation

/-! # Agreement of the Isabelle/HOL quotation backends -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.HOL.Quotation

open HOLLight
open Institution.Metatheory (HolSig)

universe u

variable {sig : Signature} {S : HolSig} {Γ : List Ty} {A : Ty}

/-- Equality of functions of the model and all environments, at any object type. -/
theorem denote_eq {e : HOLLight.Shallow.Term.{u} sig Γ A}
    (q : HOLLight.Shallow.Quote sig Γ A e) : q.toChecked.denote = nativeTerm q :=
  q.denote_toChecked

/-- At any valuation in a Pure model with the HOL judgment, satisfaction
agrees with the native predicate. Free parameters need not be closed. -/
theorem holds_iff {p : HOL.Shallow.Proposition.{u} S Γ} (q : HOL.Shallow.Quote S Γ p)
    (N : Pure.Model.{u} S) (h : N.judge = Carrier.Truth) (ρ : TypeValuation.{u})
    (ν : FreeEnv N.object ρ) (π : Nat → Prop) (η : BoundEnv N.object ρ Γ) :
    Pure.Holds N ρ ν π η (checkedProp q).val ↔ nativeProp q N.object ρ ν π η := by
  rcases N with ⟨M, judge⟩
  cases h
  exact q.holds M ρ ν π η

end Silmaril.Logic.Isabelle.HOL.Quotation
