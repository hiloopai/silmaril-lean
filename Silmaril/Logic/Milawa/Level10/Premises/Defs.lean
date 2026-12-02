module

public import Silmaril.Logic.Milawa.ClauseRewrite.Defs

@[expose] public section

namespace Silmaril.Milawa.Level10

open ClauseRewrite
open Level1 (Appeal)

/-- Source remove-duplicates keeps the last occurrence. -/
def keepLast : List Formula → List Formula
  | [] => []
  | head :: tail => if tail.contains head then keepLast tail else head :: keepLast tail

structure PlanPremises where
  residual : Option Formula
  forced : List Formula

def PlanPremises.formulas (premises : PlanPremises) : List Formula :=
  premises.residual.toList ++ premises.forced

def PlanPremises.fromOccurrences (prime : List Term) (forced : List Formula) : PlanPremises :=
  ⟨clause prime, keepLast forced⟩

structure PlanProofs where
  residual : Option Appeal
  forced : List Appeal

/-- Match the exact child vector before assigning its proof roles. A forced
lookup sees only the forced segment, even if the residual has the same claim. -/
def PlanPremises.bind (premises : PlanPremises) (children : List Appeal) : Option PlanProofs :=
  match premises.residual, children with
  | none, forced =>
    if forced.map Appeal.claim == premises.forced then some ⟨none, forced⟩ else none
  | some goal, proof :: forced =>
    if proof.claim == goal && forced.map Appeal.claim == premises.forced then
      some ⟨some proof, forced⟩
    else none
  | some _, [] => none

/-- The low builder uses the first matching proof for each forced occurrence. -/
def restoreForced (occurrences : List Formula) (forced : List Appeal) : Option (List Appeal) :=
  occurrences.mapM fun goal => forced.find? fun proof => proof.claim == goal

def binary (name : String) (lhs rhs : Term) : Term :=
  .call name (.cons lhs (.cons rhs .nil))

def equalWhenDiff : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  .por (.pequal x y) (.pequal (binary "EQUAL" x y) (.quote .nil))

def instantiate (sigma : Substitution) (proof : Appeal) : Appeal :=
  .node .instantiation (proof.claim.substitute sigma) [proof] (.substitution sigma)

def expandRight (right : Formula) (proof : Appeal) : Appeal :=
  commute right proof.claim (expand right proof)

/-- The atomic branch of LOGIC.COMPILE-FORMULA followed by
CLAUSE.MAKE-CLAUSE-FROM-ARBITRARY-FORMULA. -/
def atomicForcedClause : Formula → Option (List Term)
  | .pequal lhs rhs => some [binary "EQUAL" lhs rhs]
  | _ => none

def atomicForcedCandidate (goal : Formula) (proof : Appeal) : Option Appeal := do
  let .pequal lhs rhs := goal | none
  let term := binary "EQUAL" lhs rhs
  let equality := Formula.pequal term (.quote .nil)
  let expected := literal term
  if proof.claim != expected then none else
    let axiomProof := Appeal.node .axiom equalWhenDiff [] .none
    let instanceProof := instantiate [("X", lhs), ("Y", rhs)] axiomProof
    let implication := commute goal equality instanceProof
    return contract goal (cut goal goal implication (expandRight goal proof))

def lowerAtomicForced (ctx : Context) (goal : Formula) (proof : Appeal) : Option Appeal := do
  let candidate ← atomicForcedCandidate goal proof
  checkWitness ctx goal [proof] candidate

/-- The Level 11 forced-clause bridge for atomic forced formulas. The two
vectors are read in lockstep and both must be exhausted. -/
def lowerAtomicForcedList (ctx : Context) : List Formula → List Appeal → Option (List Appeal)
  | [], [] => some []
  | goal :: goals, proof :: proofs => do
    let head ← lowerAtomicForced ctx goal proof
    let tail ← lowerAtomicForcedList ctx goals proofs
    return head :: tail
  | _, _ => none

end Silmaril.Milawa.Level10
