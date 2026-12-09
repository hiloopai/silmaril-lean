module

public import Silmaril.Logic.Milawa.Level1.Defs

/-! The two case-splitting rules dispatched by Milawa Level 4 in ACL2 8.7. -/

@[expose] public section

namespace Silmaril.Milawa.Level4.CaseSplit

open Formula (pequal pnot por)

def plainName : String := "CLAUSE.CASES-LEMMA1-BLDR"

def disjoinedName : String := "CLAUSE.DISJOINED-CASES-LEMMA1-BLDR"

/-- The two premises differ in the polarity of the test's equality to NIL. -/
def thenCase (test value branch : Term) : Formula :=
  por (pequal test (.quote .nil)) (pequal value branch)

def elseCase (test value branch : Term) : Formula :=
  por (pnot (pequal test (.quote .nil))) (pequal value branch)

def result (test value ifTrue ifFalse : Term) : Formula :=
  pequal value (.call "IF" (.cons test (.cons ifTrue (.cons ifFalse .nil))))

/-- The exact formula registered as `clause.cases-lemma` in the source. -/
def casesTheorem : Formula :=
  let test := Term.var "X"
  let value := Term.var "A"
  let ifTrue := Term.var "Y"
  let ifFalse := Term.var "Z"
  por (pnot (thenCase test value ifTrue))
    (por (pnot (elseCase test value ifFalse)) (result test value ifTrue ifFalse))

/-- The source builder's context requirements for these two rules. -/
def Obligations (ctx : Context) : Prop :=
  ctx.hasArity "IF" 3 = true ∧ casesTheorem ∈ ctx.theorems

def SourceGuard (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Prop :=
  extrasNil = true ∧
    ∃ test value ifTrue ifFalse,
      (method = plainName ∧ claim = result test value ifTrue ifFalse ∧
        premises = [thenCase test value ifTrue, elseCase test value ifFalse]) ∨
      (∃ p, method = disjoinedName ∧ claim = por p (result test value ifTrue ifFalse) ∧
        premises = [por p (thenCase test value ifTrue), por p (elseCase test value ifFalse)])

/-- Neither generated local guard consults the arity table. The source wrapper
checks the arity of IF and availability of the case theorem separately. -/
def sourceOk (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Bool :=
  extrasNil &&
    if method == plainName then
      match claim with
      | .pequal a (.call "IF" (.cons x (.cons y (.cons z .nil)))) =>
        decide (premises = [thenCase x a y, elseCase x a z])
      | _ => false
    else if method == disjoinedName then
      match claim with
      | .por p (.pequal a (.call "IF" (.cons x (.cons y (.cons z .nil))))) =>
        decide (premises = [por p (thenCase x a y), por p (elseCase x a z)])
      | _ => false
    else false

end Silmaril.Milawa.Level4.CaseSplit
