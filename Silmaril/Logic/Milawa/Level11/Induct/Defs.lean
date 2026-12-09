module

public import Silmaril.Logic.Milawa.Level11.Bridges.Defs

/-! The typed source validator for `TACTIC.INDUCT` at ACL2 8.7.
The three extras fields retain the independent test and substitution-row lists. -/

@[expose] public section

namespace Silmaril.Milawa.Level11.Induct

structure Extras where
  measure : Term
  tests : List Term
  substitutions : List (List Substitution)
  deriving Repr

def Extras.shapeOk (extras : Extras) : Bool :=
  extras.measure.syntaxOk && extras.tests.all Term.syntaxOk &&
    extras.substitutions.all (fun row => row.all substitutionOk) &&
    (extras.tests.length == extras.substitutions.length)

def Extras.envOk (ctx : Context) (extras : Extras) : Bool :=
  termAt ctx extras.measure && extras.tests.all (termAt ctx) &&
    extras.substitutions.all (fun row => row.all (fun sigma => sigma.all (termAt ctx ∘ Prod.snd)))

def Extras.cases (extras : Extras) : Level1.InductionCases :=
  (extras.tests.map literal).zip extras.substitutions

def ifTerm (test yes no : Term) : Term :=
  Level11.ifTerm test yes no

def equalTerm (left right : Term) : Term :=
  call2 "EQUAL" left right

/-- `logic.compile-formula` in the pinned source. -/
def formulaTerm : Formula → Term := compileFormula

/-- The exact formula vector passed to `build.induction`. Measure premises have
case order on the outside and substitution order within each case. -/
def premises (claim : Formula) (extras : Extras) : List Formula :=
  let cases := extras.cases
  Level1.basisStep claim cases :: Level1.ordinalStep extras.measure ::
    (cases.map fun (q, row) => Level1.inductionStep claim q row) ++
    (cases.flatMap fun (q, row) => row.map (Level1.measureStep extras.measure q))

def childGoals (claim : Formula) (extras : Extras) : Goals :=
  (premises claim extras).map fun f => [formulaTerm f]

/-- `tactic.induct-okp` after decoding the INDUCT tag and three-field tuple.
The skeleton's goal-shape and goal-arity checks are separate. -/
def shapeOk (extras : Extras) (old current : Goals) : Bool :=
  match old with
  | (head :: tail) :: rest =>
      let claim := Level1.disjoin (literal head) (tail.map literal)
      extras.shapeOk && current == (childGoals claim extras ++ rest)
  | _ => false

/-- The INDUCT transition with the surrounding skeleton's goal checks. -/
def sourceStepOk (ctx : Context) (extras : Extras) (old current : Goals) : Bool :=
  shapeOk extras old current && extras.envOk ctx && goalsOk ctx old && goalsOk ctx current

end Silmaril.Milawa.Level11.Induct
