module

public import Silmaril.Logic.FirstOrder.Variables.Defs
public import Silmaril.Logic.Egg.Core.Explanation

@[expose] public section

/-! # Local signed rules for many-sorted first-order tableaux

The branch uses the FOL institution's formulas and a single sorted variable context.
Gamma (true universal, false existential) adds a typed instance and retains the
quantified assertion for use with other terms. Existentials use `Variables.existsFormula`.
Delta (false universal, true existential) introduces a fresh parameter at index zero.
The old branch is shifted into the successor coordinates. A witness extends the
valuation in the same structure, including when other sorts have empty carriers.

Each step requires a caller-supplied principal occurrence and, for gamma, a term.
-/

namespace Silmaril.Logic.Tableau.FirstOrder

open Silmaril.Logic.Institution.Examples
open Silmaril.Logic.Egg.Core
open Silmaril.Logic.FirstOrder.Variables

variable {S : FOL.Signature}

/-- A substitution supplies a term in the target context of each source variable's sort. -/
abbrev Substitution {k l : Nat} (Γ : Fin k → S.S) (Δ : Fin l → S.S) :=
  (i : Fin k) → EQ.Term S.toSignature Δ (Γ i)

/-- Lift a substitution under a binder, shifting each supplied term past the binder. -/
def liftSubstitution {k l : Nat} {Γ : Fin k → S.S} {Δ : Fin l → S.S}
    {Ξ : Fin (k + 1) → S.S} (tail : Ξ ∘ Fin.succ = Γ) (σ : Substitution Γ Δ) :
    Substitution Ξ (Fin.cases (Ξ 0) Δ) :=
  Fin.cases (.var 0) fun i =>
    cast (congrArg (EQ.Term S.toSignature _) (congrFun tail i).symm)
      (termRename Fin.succ (fun _ => rfl) (σ i))

/-- Capture-avoiding substitution on the institution's sorted formulas. -/
def substitute {k l : Nat} {Γ : Fin k → S.S} {Δ : Fin l → S.S}
    (σ : Substitution Γ Δ) : FOL.Formula S Γ → FOL.Formula S Δ
  | .eq t u => .eq (Pattern.instantiate σ t) (Pattern.instantiate σ u)
  | .rel r args => .rel r fun i => Pattern.instantiate σ (args i)
  | .tt => .tt
  | .not p => .not (substitute σ p)
  | .and p q => .and (substitute σ p) (substitute σ q)
  | .all tail p => .all (consTail _ Δ) (substitute (liftSubstitution tail σ) p)

/-- Instantiate the bound coordinate. The term's type checks its scope and sort. -/
def instantiate {k : Nat} {Γ : Fin k → S.S} {Ξ : Fin (k + 1) → S.S}
    (tail : Ξ ∘ Fin.succ = Γ) (body : FOL.Formula S Ξ) (t : EQ.Term S.toSignature Γ (Ξ 0)) :
    FOL.Formula S Γ :=
  substitute (Fin.cases t fun i =>
    cast (congrArg (EQ.Term S.toSignature Γ) (congrFun tail i).symm) (.var i)) body

structure SignedFormula {k : Nat} (Γ : Fin k → S.S) where
  formula : FOL.Formula S Γ
  positive : Bool

def SignedFormula.Holds {k : Nat} {Γ : Fin k → S.S}
    (M : FOL.Structure S) (a : ∀ i, M.carrier (Γ i)) (f : SignedFormula Γ) : Prop :=
  if f.positive then f.formula.Holds M a else ¬ f.formula.Holds M a

abbrev Branch {k : Nat} (Γ : Fin k → S.S) := List (SignedFormula Γ)

def Branch.Holds {k : Nat} {Γ : Fin k → S.S}
    (M : FOL.Structure S) (a : ∀ i, M.carrier (Γ i)) (b : Branch Γ) : Prop :=
  ∀ f ∈ b, f.Holds M a

def Branch.Unsatisfiable {k : Nat} {Γ : Fin k → S.S} (b : Branch Γ) : Prop :=
  ∀ (M : FOL.Structure S) (a : ∀ i, M.carrier (Γ i)), ¬ b.Holds M a

/-- Assert closed premises and deny the closed conclusion in their common empty context. -/
def Branch.ofEntailment {Γ : Fin 0 → S.S} (premises : List (FOL.Formula S Γ))
    (conclusion : FOL.Formula S Γ) : Branch Γ :=
  ⟨conclusion, false⟩ :: premises.map (fun p => ⟨p, true⟩)

/-- Embed the entire branch below the new coordinate, which is fresh for every old formula. -/
def Branch.weaken {k : Nat} {Γ : Fin k → S.S} {Ξ : Fin (k + 1) → S.S}
    (b : Branch Γ) (tail : Ξ ∘ Fin.succ = Γ) : Branch Ξ :=
  b.map fun f => ⟨rename Fin.succ (congrFun tail) f.formula, f.positive⟩

/-- Local expansion evidence. The caller selects the principal occurrence and any gamma term.
A delta step opens the binder at slot zero, shifting all old branch variables to successors. -/
inductive Expansion : {k l : Nat} → {Γ : Fin k → S.S} → {Δ : Fin l → S.S} →
    Branch Γ → Branch Δ → Prop where
  | gammaAll {k : Nat} {Γ : Fin k → S.S} {Ξ : Fin (k + 1) → S.S} {b : Branch Γ}
      {tail : Ξ ∘ Fin.succ = Γ} {body : FOL.Formula S Ξ} (t : EQ.Term S.toSignature Γ (Ξ 0)) :
      ⟨.all tail body, true⟩ ∈ b → Expansion b (⟨instantiate tail body t, true⟩ :: b)
  | gammaExists {k : Nat} {Γ : Fin k → S.S} {b : Branch Γ}
      {s : S.S} {body : FOL.Formula S (Fin.cases s Γ)} (t : EQ.Term S.toSignature Γ s) :
      ⟨existsFormula s body, false⟩ ∈ b →
      Expansion b (⟨instantiate (consTail s Γ) body t, false⟩ :: b)
  | deltaAll {k : Nat} {Γ : Fin k → S.S} {Ξ : Fin (k + 1) → S.S} {b : Branch Γ}
      {tail : Ξ ∘ Fin.succ = Γ} {body : FOL.Formula S Ξ} :
      ⟨.all tail body, false⟩ ∈ b → Expansion b (⟨body, false⟩ :: b.weaken tail)
  | deltaExists {k : Nat} {Γ : Fin k → S.S} {b : Branch Γ}
      {s : S.S} {body : FOL.Formula S (Fin.cases s Γ)} :
      ⟨existsFormula s body, true⟩ ∈ b →
      Expansion b (⟨body, true⟩ :: b.weaken (consTail s Γ))

end Silmaril.Logic.Tableau.FirstOrder
