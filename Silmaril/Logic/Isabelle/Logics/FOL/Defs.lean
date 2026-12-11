module

public import Silmaril.Logic.Consequence.FirstOrder.Syntax.Defs
public import Silmaril.Logic.Consequence.Derivation.Defs

/-!
# The single-sorted object judgments of Isabelle/IFOL and Isabelle/FOL

The rules follow Isabelle2026 `src/FOL/{IFOL,FOL}.thy`. Object implication,
disjunction and existence are primitive, including in intuitionistic proofs.
-/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.FOL

open Institution.Examples

/-- Countably many function and relation symbols at each arity. -/
abbrev signature : UFOL.Signature := ⟨fun _ => ℕ, fun _ => ℕ⟩

/-- The ordinary first-order terms with `k` variables in scope. -/
abbrev Term := UFOL.Term signature

/-- Single-sorted formulas. A binder introduces variable zero. -/
inductive Formula : ℕ → Type
  | eq {k} (a b : Term k) : Formula k
  | rel {k n} (r : ℕ) (args : Fin n → Term k) : Formula k
  | bot {k} : Formula k
  | conj {k} (P Q : Formula k) : Formula k
  | disj {k} (P Q : Formula k) : Formula k
  | imp {k} (P Q : Formula k) : Formula k
  | all {k} (P : Formula (k + 1)) : Formula k
  | ex {k} (P : Formula (k + 1)) : Formula k

namespace Formula

variable {k m : ℕ}

/-- The source definition of negation. -/
abbrev neg (P : Formula k) := P.imp .bot

/-- The source definition of equivalence. -/
abbrev iff (P Q : Formula k) := (P.imp Q).conj (Q.imp P)

/-- Simultaneous substitution, lifting all terms under either binder. -/
def subst : {k m : ℕ} → (Fin k → Term m) → Formula k → Formula m
  | _, _, σ, .eq a b => .eq (a.subst σ) (b.subst σ)
  | _, _, σ, .rel r args => .rel r fun i => (args i).subst σ
  | _, _, _, .bot => .bot
  | _, _, σ, .conj P Q => .conj (P.subst σ) (Q.subst σ)
  | _, _, σ, .disj P Q => .disj (P.subst σ) (Q.subst σ)
  | _, _, σ, .imp P Q => .imp (P.subst σ) (Q.subst σ)
  | _, _, σ, .all P => .all (P.subst (UFOL.liftSubst σ))
  | _, _, σ, .ex P => .ex (P.subst (UFOL.liftSubst σ))

/-- Add an unused innermost variable. -/
abbrev shift (P : Formula k) : Formula (k + 1) := P.subst fun i => .var i.succ

/-- Instantiate the innermost variable without capturing free variables. -/
abbrev inst (P : Formula (k + 1)) (t : Term k) : Formula k :=
  P.subst (Fin.cases t UFOL.Term.var)

end Formula

/-- A local object judgment. External tree assumptions are entire judgments. -/
structure Seq where
  k : ℕ
  ctx : List (Formula k)
  goal : Formula k

/-- Source rule names plus the two structural context operations. -/
inductive Rule
  | hyp | weaken | refl | subst | conjI | conjunct1 | conjunct2
  | disjI1 | disjI2 | disjE | impI | mp | falseE | allI | spec | exI | exE | classical
  deriving DecidableEq

/-- Rule instances. In `exE` neither the context nor the result can depend on the witness. -/
inductive Step : Rule → List Seq → Seq → Prop
  | hyp {k Γ P} (h : P ∈ Γ) : Step .hyp [] ⟨k, Γ, P⟩
  | weaken {k Γ Δ P} (h : Γ ⊆ Δ) : Step .weaken [⟨k, Γ, P⟩] ⟨k, Δ, P⟩
  | refl {k Γ a} : Step .refl [] ⟨k, Γ, .eq a a⟩
  | subst {k Γ a b} (P : Formula (k + 1)) :
      Step .subst [⟨k, Γ, .eq a b⟩, ⟨k, Γ, P.inst a⟩] ⟨k, Γ, P.inst b⟩
  | conjI {k Γ P Q} : Step .conjI [⟨k, Γ, P⟩, ⟨k, Γ, Q⟩] ⟨k, Γ, .conj P Q⟩
  | conjunct1 {k Γ P Q} : Step .conjunct1 [⟨k, Γ, .conj P Q⟩] ⟨k, Γ, P⟩
  | conjunct2 {k Γ P Q} : Step .conjunct2 [⟨k, Γ, .conj P Q⟩] ⟨k, Γ, Q⟩
  | disjI1 {k Γ P Q} : Step .disjI1 [⟨k, Γ, P⟩] ⟨k, Γ, .disj P Q⟩
  | disjI2 {k Γ P Q} : Step .disjI2 [⟨k, Γ, Q⟩] ⟨k, Γ, .disj P Q⟩
  | disjE {k Γ P Q R} :
      Step .disjE [⟨k, Γ, .disj P Q⟩, ⟨k, P :: Γ, R⟩, ⟨k, Q :: Γ, R⟩] ⟨k, Γ, R⟩
  | impI {k Γ P Q} : Step .impI [⟨k, P :: Γ, Q⟩] ⟨k, Γ, .imp P Q⟩
  | mp {k Γ P Q} : Step .mp [⟨k, Γ, .imp P Q⟩, ⟨k, Γ, P⟩] ⟨k, Γ, Q⟩
  | falseE {k Γ P} : Step .falseE [⟨k, Γ, .bot⟩] ⟨k, Γ, P⟩
  | allI {k Γ P} : Step .allI [⟨k + 1, Γ.map Formula.shift, P⟩] ⟨k, Γ, .all P⟩
  | spec {k Γ P} (t : Term k) : Step .spec [⟨k, Γ, .all P⟩] ⟨k, Γ, P.inst t⟩
  | exI {k Γ P} (t : Term k) : Step .exI [⟨k, Γ, P.inst t⟩] ⟨k, Γ, .ex P⟩
  | exE {k Γ P R} : Step .exE [⟨k, Γ, .ex P⟩, ⟨k + 1, P :: Γ.map Formula.shift, R.shift⟩] ⟨k, Γ, R⟩
  | classical {k Γ P} : Step .classical [⟨k, P.neg :: Γ, P⟩] ⟨k, Γ, P⟩

/-- Classical natural deduction. -/
def system : Consequence.DerivationSystem Seq := ⟨Rule, Step⟩

end Silmaril.Logic.Isabelle.Logics.FOL
