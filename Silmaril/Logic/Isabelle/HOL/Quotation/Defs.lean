module

public import Silmaril.Logic.Isabelle.HOL.Shallow.Thms

/-! # Backend results and capture-avoiding splices for Isabelle/HOL -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.HOL.Quotation

open HOLLight
open Institution.Metatheory (HolSig)

universe u

variable {sig : Signature} {S : HolSig} {Γ : List Ty} {A : Ty}
  {e : HOLLight.Shallow.Term.{u} sig Γ A} {p : HOL.Shallow.Proposition.{u} S Γ}

/-- Return the Lean function built by the object quotation constructors. -/
abbrev nativeTerm (_ : HOLLight.Shallow.Quote sig Γ A e) : HOLLight.Shallow.Term.{u} sig Γ A := e

/-- The deep proposition backend. At `Γ = []` this is a Pure sentence. -/
def checkedProp (q : HOL.Shallow.Quote S Γ p) : {φ : Pure.Formula // φ.WellFormed S Γ} :=
  ⟨q.formula, q.wf⟩

/-- Return the Lean predicate built by the Pure quotation constructors. -/
abbrev nativeProp (_ : HOL.Shallow.Quote S Γ p) : HOL.Shallow.Proposition.{u} S Γ := p

/-- Ignore the variable most recently bound by the surrounding quotation. -/
def outer {M : Model.{u} sig} {ρ : TypeValuation.{u}} (η : BoundEnv M ρ (A :: Γ)) :
    BoundEnv M ρ Γ :=
  fun i B hi => η (i + 1) B hi

/-- Shift an open object representative without changing its free variables. -/
def weakenTerm (B : Ty) (q : HOLLight.Shallow.Quote sig Γ A e) :
    HOLLight.Shallow.Quote sig (B :: Γ) A (fun M ρ ν η => e M ρ ν (outer η)) where
  term := q.term.weaken
  typing := q.typing.weaken B
  eval M ρ ν η := (q.eval M ρ ν (outer η)).rename Nat.succ η (fun _ _ h => h) (fun _ _ _ => rfl)

/-- Move an open judgment across the same object binder. -/
def weakenProp (B : Ty) (q : HOL.Shallow.Quote S Γ p) :
    HOL.Shallow.Quote S (B :: Γ) (fun M ρ ν π η => p M ρ ν π (outer η)) where
  formula := q.formula.weaken
  wf := q.wf.subst _ (fun _ _ hi wf => .bvar hi wf)
  holds M ρ ν π η :=
    (Pure.holds_subst_iff q.wf _ (outer η) η (fun _ _ hi wf => .bvar η hi wf)).trans
      (q.holds M ρ ν π (outer η))

end Silmaril.Logic.Isabelle.HOL.Quotation
