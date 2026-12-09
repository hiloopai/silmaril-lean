module

public import Silmaril.Logic.Milawa.Level4.AuxSplit.Defs

/-! Typed guards for the two auxiliary double-negate arms and positive split 1. -/

@[expose] public section

namespace Silmaril.Milawa.Level4.SplitExtensions

open Formula (pequal por)
open AuxSplit (Branches literal notTerm ifTerm)

inductive Rule where
  | doubleNegateOne | doubleNegateTwo | positiveOne
  deriving DecidableEq

def Rule.tag : Rule → String
  | .doubleNegateOne => "CLAUSE.AUX-SPLIT-DOUBLE-NEGATE-LEMMA1-BLDR"
  | .doubleNegateTwo => "CLAUSE.AUX-SPLIT-DOUBLE-NEGATE-LEMMA2-BLDR"
  | .positiveOne => "CLAUSE.AUX-SPLIT-POSITIVE-1-BLDR"

def iffTerm (a b : Term) : Term := .call "IFF" (.cons a (.cons b .nil))

def iffTrue (a b : Term) : Formula := pequal (iffTerm a b) (.quote .truth)

inductive Shape where
  | doubleNegateOne (a b : Term) (p q : Formula)
  | doubleNegateTwo (a b : Term) (p : Formula)
  | positiveOne (branches : Branches) (p q : Formula)

def Shape.rule : Shape → Rule
  | .doubleNegateOne .. => .doubleNegateOne
  | .doubleNegateTwo .. => .doubleNegateTwo
  | .positiveOne .. => .positiveOne

def Shape.claim : Shape → Formula
  | .doubleNegateOne a _ p q => por (por (literal a) p) q
  | .doubleNegateTwo a _ p => por (literal a) p
  | .positiveOne b p q => por (por (literal (ifTerm b)) p) q

def Shape.premises : Shape → List Formula
  | .doubleNegateOne a b p q => [por (por (literal b) p) q, iffTrue a b]
  | .doubleNegateTwo a b p => [por (literal b) p, iffTrue a b]
  | .positiveOne b p q =>
    [por (por (literal (notTerm b.test)) (por (literal b.yes) p)) q,
     por (por (literal b.test) (por (literal b.no) p)) q]

def extract : Rule → Formula → List Formula → Option Shape
  | .doubleNegateOne, .por (.por (.pnot (.pequal a (.quote (.symbol "NIL")))) p) q,
      [_, .pequal (.call "IFF" (.cons _ (.cons b .nil))) (.quote (.symbol "T"))] =>
    some (.doubleNegateOne a b p q)
  | .doubleNegateTwo, .por (.pnot (.pequal a (.quote (.symbol "NIL")))) p,
      [_, .pequal (.call "IFF" (.cons _ (.cons b .nil))) (.quote (.symbol "T"))] =>
    some (.doubleNegateTwo a b p)
  | .positiveOne,
      .por (.por (.pnot (.pequal (.call "IF" (.cons x (.cons y (.cons z .nil))))
        (.quote (.symbol "NIL")))) p) q, _ => some (.positiveOne ⟨x, y, z⟩ p q)
  | _, _, _ => none

/-- These source recognizers take exactly two ordered proof inputs and NIL extras. -/
def SourceGuard (rule : Rule) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Prop :=
  extrasNil = true ∧ ∃ shape : Shape,
    rule = shape.rule ∧ claim = shape.claim ∧ premises = shape.premises

def sourceOk (rule : Rule) (claim : Formula) (premises : List Formula) (extrasNil : Bool) : Bool :=
  extrasNil && match extract rule claim premises with
  | some shape => decide (premises = shape.premises)
  | none => false

end Silmaril.Milawa.Level4.SplitExtensions
