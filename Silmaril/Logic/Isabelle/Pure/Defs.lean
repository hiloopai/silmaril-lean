module

public import Silmaril.Logic.Institution.Metatheory.HOL.Semantics
public import Silmaril.Logic.Institution.Room
public import Mathlib.CategoryTheory.Discrete.Basic

@[expose] public section

/-! # A fragment of Isabelle/Pure over the HOL object language -/

namespace Silmaril.Logic.Isabelle.Pure

open CategoryTheory HOLLight Institution
open Institution.Metatheory (HolSig)

universe u

/-- Syntax of type `prop`. Object terms have HOL types. In particular, `trueprop`
takes a term of type `bool`. The binder `all` shares the term language's de Bruijn indices. -/
inductive Formula where
  | param (name : Nat)
  | trueprop (p : Tm)
  | eq (A : Ty) (s t : Tm)
  | propEq (p q : Formula)
  | imp (p q : Formula)
  | all (A : Ty) (body : Formula)

/-- Pure formation at an object signature and bound variable context. -/
def Formula.WellFormed (S : HolSig) (Γ : List Ty) : Formula → Prop
  | .param _ => True
  | .trueprop p => HasType S.sig Γ p .bool
  | .eq A s t => HasType S.sig Γ s A ∧ HasType S.sig Γ t A
  | .propEq p q | .imp p q => p.WellFormed S Γ ∧ q.WellFormed S Γ
  | .all A body => A.WellFormed S.sig.tyOps ∧ body.WellFormed S (A :: Γ)

/-- Locally closed and typed. Type, object and proposition parameters may be free. -/
abbrev Sentence (S : HolSig) := {p : Formula // p.WellFormed S []}

/-- Substitute for ambient bound object variables. Lift under each Pure binder
just as under a lambda in the object language. -/
def Formula.subst (σ : Nat → Tm) : Formula → Formula
  | .param n => .param n
  | .trueprop p => .trueprop (p.subst σ)
  | .eq A s t => .eq A (s.subst σ) (t.subst σ)
  | .propEq p q => .propEq (p.subst σ) (q.subst σ)
  | .imp p q => .imp (p.subst σ) (q.subst σ)
  | .all A p => .all A (p.subst (Tm.liftSub σ))

def Formula.weaken (p : Formula) : Formula := p.subst (fun i => .bvar (i + 1))

def Formula.instantiate (p : Formula) (t : Tm) : Formula := p.subst (Tm.openSub t)

/-- Natural deduction in the fragment. `E` contains global sentences and `H`
contains local assumptions. Generalization shifts every local assumption out of
the scope of the new variable. -/
inductive Derives {S : HolSig} (E : Set (Sentence S)) : List Ty → List Formula → Formula → Prop where
  | extra (φ : Sentence S) (h : φ ∈ E) : Derives E [] [] φ.val
  | reuse {Γ H p} : Derives E [] [] p → Derives E Γ H p
  | hyp {Γ H p} (hp : p.WellFormed S Γ) (h : p ∈ H) : Derives E Γ H p
  | impI {Γ H p q} (hp : p.WellFormed S Γ) :
      Derives E Γ (p :: H) q → Derives E Γ H (.imp p q)
  | impE {Γ H p q} : Derives E Γ H (.imp p q) → Derives E Γ H p → Derives E Γ H q
  | propEqI {Γ H p q} :
      Derives E Γ H (.imp p q) → Derives E Γ H (.imp q p) → Derives E Γ H (.propEq p q)
  | propEqE {Γ H p q} : Derives E Γ H (.propEq p q) → Derives E Γ H p → Derives E Γ H q
  | propEqSymm {Γ H p q} : Derives E Γ H (.propEq p q) → Derives E Γ H (.propEq q p)
  | refl {Γ H A t} (ht : HasType S.sig Γ t A) : Derives E Γ H (.eq A t t)
  | substEq {Γ H A s t} {p : Formula} (hp : p.WellFormed S (A :: Γ)) :
      Derives E Γ H (.eq A s t) → Derives E Γ H (p.instantiate s) →
      Derives E Γ H (p.instantiate t)
  | allI {Γ H A p} (hA : A.WellFormed S.sig.tyOps) (hH : ∀ q ∈ H, q.WellFormed S Γ) :
      Derives E (A :: Γ) (H.map Formula.weaken) p → Derives E Γ H (.all A p)
  | allE {Γ H A p t} (ht : HasType S.sig Γ t A) :
      Derives E Γ H (.all A p) → Derives E Γ H (p.instantiate t)

/-- A full-function object model with an interpretation of the judgment constant.
The empty axiom family leaves this interpretation unconstrained. -/
structure Model (S : HolSig) where
  object : HOLLight.Model.{u} S.sig
  judge : Carrier.bool.{u} → Prop

/-- Restrict the object signature and keep the judgment constant. -/
def Model.reduct {S T : HolSig} (h : S ≤ T) (M : Model.{u} T) : Model.{u} S :=
  ⟨Institution.Metatheory.HOL.Model.reduct h M.object, M.judge⟩

/-- Evaluate the whole meta-proposition at a single valuation. -/
def Holds {S : HolSig} (M : Model.{u} S) (ρ : TypeValuation.{u})
    (ν : FreeEnv M.object ρ) (π : Nat → Prop) {Γ : List Ty}
    (η : BoundEnv M.object ρ Γ) : Formula → Prop
  | .param n => π n
  | .trueprop p => ∃ b, Eval M.object ρ ν η p .bool b ∧ M.judge b
  | .eq A s t => ∃ x, Eval M.object ρ ν η s A x ∧ Eval M.object ρ ν η t A x
  | .propEq p q => Holds M ρ ν π η p ↔ Holds M ρ ν π η q
  | .imp p q => Holds M ρ ν π η p → Holds M ρ ν π η q
  | .all A p => ∀ x : Value M.object ρ A, Holds M ρ ν π (η.extend x) p

/-- Universal closure over all three kinds of free parameters. -/
def Valid {S : HolSig} (M : Model.{u} S) (p : Sentence S) : Prop :=
  ∀ ρ ν π, Holds M ρ ν π BoundEnv.empty p.val

/-- The base room uses a discrete model category, as in the HOL sequent institution. -/
def room (S : HolSig) : Room.{0, u + 1, u + 1} where
  Sen := Sentence S
  Mod := Cat.of (Discrete (Model.{u} S))
  Sat M := Valid M.as

end Silmaril.Logic.Isabelle.Pure
