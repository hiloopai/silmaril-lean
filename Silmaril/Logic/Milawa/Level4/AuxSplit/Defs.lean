module

public import Silmaril.Logic.Milawa.Level4.Wrapper.Defs

/-! Typed local guards for four of the live Level 4 auxiliary split rules. -/

@[expose] public section

namespace Silmaril.Milawa.Level4.AuxSplit

open Formula (por pnot)

inductive Shape where
  | positive
  | positiveWithTail (tail : Formula)
  | negative
  | disjoinedNegative (side : Formula)

def Shape.method : Shape → String
  | .positive => "CLAUSE.AUX-SPLIT-POSITIVE-BLDR"
  | .positiveWithTail _ => "CLAUSE.AUX-SPLIT-POSITIVE-2-BLDR"
  | .negative => "CLAUSE.AUX-SPLIT-NEGATIVE-BLDR"
  | .disjoinedNegative _ => "CLAUSE.DISJOINED-AUX-SPLIT-NEGATIVE-BLDR"

def Shape.isNegative : Shape → Bool
  | .positive | .positiveWithTail _ => false
  | .negative | .disjoinedNegative _ => true

structure Branches where
  test : Term
  yes : Term
  no : Term

def notTerm (term : Term) : Term := .call "NOT" (.cons term .nil)

def ifTerm (b : Branches) : Term := .call "IF" (.cons b.test (.cons b.yes (.cons b.no .nil)))

def choosePolarity (negative : Bool) (term : Term) : Term :=
  if negative then notTerm term else term

def literal (term : Term) : Formula := pnot (.pequal term (.quote .nil))

def thenFormula (negative : Bool) (b : Branches) : Formula :=
  por (literal (notTerm b.test)) (literal (choosePolarity negative b.yes))

def elseFormula (negative : Bool) (b : Branches) : Formula :=
  por (literal b.test) (literal (choosePolarity negative b.no))

def result (negative : Bool) (b : Branches) : Formula :=
  literal (choosePolarity negative (ifTerm b))

def Shape.claim (shape : Shape) (b : Branches) : Formula :=
  let f := result shape.isNegative b
  match shape with
  | .positive | .negative => f
  | .positiveWithTail p => por f p
  | .disjoinedNegative p => por p f

def Shape.premises (shape : Shape) (b : Branches) : List Formula :=
  let first := thenFormula shape.isNegative b
  let second := elseFormula shape.isNegative b
  match shape with
  | .positive | .negative => [first, second]
  | .positiveWithTail p => [por first p, por second p]
  | .disjoinedNegative p => [por p first, por p second]

/-- Recover the split operands from the method and its exact claim shape. -/
def matchClaim : String → Formula → Option (Shape × Branches)
  | "CLAUSE.AUX-SPLIT-POSITIVE-BLDR",
      .pnot (.pequal (.call "IF" (.cons x (.cons y (.cons z .nil)))) (.quote (.symbol "NIL"))) =>
    some (.positive, ⟨x, y, z⟩)
  | "CLAUSE.AUX-SPLIT-POSITIVE-2-BLDR",
      .por (.pnot (.pequal (.call "IF" (.cons x (.cons y (.cons z .nil)))) (.quote (.symbol "NIL")))) p =>
    some (.positiveWithTail p, ⟨x, y, z⟩)
  | "CLAUSE.AUX-SPLIT-NEGATIVE-BLDR",
      .pnot (.pequal (.call "NOT" (.cons (.call "IF" (.cons x (.cons y (.cons z .nil)))) .nil))
        (.quote (.symbol "NIL"))) =>
    some (.negative, ⟨x, y, z⟩)
  | "CLAUSE.DISJOINED-AUX-SPLIT-NEGATIVE-BLDR",
      .por p (.pnot (.pequal (.call "NOT" (.cons (.call "IF" (.cons x (.cons y (.cons z .nil)))) .nil))
        (.quote (.symbol "NIL")))) =>
    some (.disjoinedNegative p, ⟨x, y, z⟩)
  | _, _ => none

def SourceGuard (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Prop :=
  extrasNil = true ∧ ∃ shape : Shape, ∃ b : Branches,
    method = shape.method ∧ claim = shape.claim b ∧ premises = shape.premises b

/-- These generated guards have proof-only inputs and no local arity tests. -/
def sourceOk (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Bool :=
  extrasNil && match matchClaim method claim with
  | some (shape, b) => decide (premises = shape.premises b)
  | none => false

end Silmaril.Milawa.Level4.AuxSplit
