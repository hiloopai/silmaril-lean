module

public import Silmaril.Logic.Milawa.Level11.Goals.Replacement

@[expose] public section

namespace Silmaril.Milawa.Level11.ConditionalEqsubst

/-- The decoded tags of the two source conditional replacement transitions. -/
inductive Variant where
  | first | all
  deriving DecidableEq, Repr

/-- The three decoded source extras, in order. -/
structure Extras where
  hypothesis : Term
  lhs : Term
  rhs : Term

def equalTerm (a b : Term) : Term := .call "EQUAL" (.cons a (.cons b .nil))

def correctness (extras : Extras) : Clause :=
  [unary "NOT" extras.hypothesis, equalTerm extras.lhs extras.rhs]

def applicable (extras : Extras) (clause : Clause) : Clause :=
  extras.hypothesis :: clause

def replaced (extras : Extras) (clause : Clause) : Clause :=
  clause.map (replaceTerm extras.lhs extras.rhs)

/-- The exact ordered source goal layouts. ALL puts all applicability goals
before the replacements, including when the two vectors are empty. -/
def nextGoals (variant : Variant) (extras : Extras) (old : Goals) : Option Goals :=
  match variant, old with
  | .first, [] => none
  | .first, first :: rest =>
    some (correctness extras :: applicable extras first :: replaced extras first :: rest)
  | .all, _ => some (correctness extras :: (old.map (applicable extras) ++ old.map (replaced extras)))

/-- The source local guard after decoding the tag and extras tuple. -/
def shapeOk (variant : Variant) (extras : Extras) (old current : Goals) : Bool :=
  extras.hypothesis.syntaxOk && extras.lhs.syntaxOk && extras.rhs.syntaxOk &&
    nextGoals variant extras old == some current

def envOk (ctx : Context) (extras : Extras) : Bool :=
  termAt ctx extras.hypothesis && termAt ctx extras.lhs && termAt ctx extras.rhs

def sourceStepOk (ctx : Context) (variant : Variant) (extras : Extras) (old current : Goals) : Bool :=
  shapeOk variant extras old current && envOk ctx extras && goalsOk ctx old && goalsOk ctx current

end Silmaril.Milawa.Level11.ConditionalEqsubst
