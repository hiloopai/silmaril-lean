module

public import Silmaril.Logic.Institution.Examples.Propositional
public import Silmaril.Logic.SAT.Institution.Defs

@[expose] public section

/-! # Signed tableaux for the classical propositional institution

The branch supplies the statements to replay. A certificate records the shape of the
rule applications, with one subtree for each alternative of a splitting rule.
-/

namespace Silmaril.Logic.Tableau.Propositional

open Silmaril.Logic.Institution.Examples.PL (Formula)
open Silmaril.Logic.SAT.Institution (Literal)

variable {P : Type}

/-- A formula asserted true (`true`) or false (`false`) on a branch. -/
structure SignedFormula (P : Type) where
  formula : Formula P
  positive : Bool

def SignedFormula.Holds (v : P → Prop) (f : SignedFormula P) : Prop :=
  if f.positive then f.formula.eval v else ¬ f.formula.eval v

/-- A branch processes pending formulas in order, collecting signed atoms. -/
structure Branch (P : Type) where
  pending : List (SignedFormula P)
  literals : List (Literal P) := []

def Branch.Holds (v : P → Prop) (b : Branch P) : Prop :=
  (∀ f ∈ b.pending, f.Holds v) ∧ (∀ l ∈ b.literals, l.evalWith Not v)

def Branch.Unsatisfiable (b : Branch P) : Prop := ∀ v, ¬ b.Holds v

/-- The premises are asserted true and the conclusion false. -/
def Branch.ofEntailment (Γ : List (Formula P)) (φ : Formula P) : Branch P :=
  ⟨⟨φ, false⟩ :: Γ.map (fun ψ => ⟨ψ, true⟩), []⟩

/-- The result of applying one tableau rule. An atomic branch still needs a closure check. -/
inductive Step (P : Type) where
  | absurd
  | atomic (literals : List (Literal P))
  | one (child : Branch P)
  | two (left right : Branch P)

def Step.Holds (v : P → Prop) : Step P → Prop
  | .absurd => False
  | .atomic literals => ∀ l ∈ literals, l.evalWith Not v
  | .one child => child.Holds v
  | .two left right => left.Holds v ∨ right.Holds v

/-- Expand the first pending signed formula. Each child inherits the remaining branch. -/
def Branch.next (b : Branch P) : Step P :=
  match b.pending with
  | [] => .atomic b.literals
  | ⟨.var p, sign⟩ :: rest => .one ⟨rest, ⟨p, sign⟩ :: b.literals⟩
  | ⟨.bot, true⟩ :: _ => .absurd
  | ⟨.bot, false⟩ :: rest => .one ⟨rest, b.literals⟩
  | ⟨.imp p q, true⟩ :: rest =>
    .two ⟨⟨p, false⟩ :: rest, b.literals⟩ ⟨⟨q, true⟩ :: rest, b.literals⟩
  | ⟨.imp p q, false⟩ :: rest => .one ⟨⟨p, true⟩ :: ⟨q, false⟩ :: rest, b.literals⟩
  | ⟨.and p q, true⟩ :: rest => .one ⟨⟨p, true⟩ :: ⟨q, true⟩ :: rest, b.literals⟩
  | ⟨.and p q, false⟩ :: rest =>
    .two ⟨⟨p, false⟩ :: rest, b.literals⟩ ⟨⟨q, false⟩ :: rest, b.literals⟩
  | ⟨.or p q, true⟩ :: rest =>
    .two ⟨⟨p, true⟩ :: rest, b.literals⟩ ⟨⟨q, true⟩ :: rest, b.literals⟩
  | ⟨.or p q, false⟩ :: rest => .one ⟨⟨p, false⟩ :: ⟨q, false⟩ :: rest, b.literals⟩

/-- An atomic branch closes when it contains both signs of some atom. -/
def hasClash [DecidableEq P] (literals : List (Literal P)) : Bool :=
  literals.any fun l =>
    l.positive && literals.any (fun r => !r.positive && decide (r.atom = l.atom))

/-- A replay tree with a closure claim at each leaf. -/
inductive Certificate where
  | close
  | step (child : Certificate)
  | split (left right : Certificate)
  deriving Repr

/-- Replay a certificate against a caller-supplied branch. A split requires both subtrees. -/
def Certificate.check [DecidableEq P] (b : Branch P) : Certificate → Bool
  | .close => match b.next with
    | .absurd => true
    | .atomic literals => hasClash literals
    | _ => false
  | .step child => match b.next with
    | .one next => child.check next
    | _ => false
  | .split left right => match b.next with
    | .two l r => left.check l && right.check r
    | _ => false

end Silmaril.Logic.Tableau.Propositional
