module

public import Silmaril.Logic.Milawa.SecondSwitch.Source.Defs

public section

namespace Silmaril.Milawa.Level4

def applyTerm (name : String) (args : List Term) : Term := .call name (.ofList args)
def nilTerm : Term := .quote .nil
def trueTerm : Term := .quote (.symbol "T")
def notTerm (arg : Term) : Term := applyTerm "NOT" [arg]

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def z : Term := .var "Z"
private def a : Term := .var "A"
local infix:64 " ≐ " => Formula.pequal
local infixr:55 " ⋎ " => Formula.por
local prefix:65 "∼" => Formula.pnot

def definitionOfNot : Formula := notTerm x ≐ applyTerm "IF" [x, nilTerm, trueTerm]

def standardizeNil (operator : String) (nilOnLeft : Bool) : Formula :=
  let args := if nilOnLeft then [nilTerm, x] else [x, nilTerm]
  applyTerm operator args ≐ notTerm x

def ifReduxNil : Formula := applyTerm "IF" [nilTerm, y, z] ≐ z

private def nonNil (term : Term) : Formula := ∼(term ≐ nilTerm)

private def auxSplit (negative : Bool) : Formula :=
  let lit := fun term => nonNil (if negative then notTerm term else term)
  ∼(nonNil (notTerm x) ⋎ lit y) ⋎ ∼(nonNil x ⋎ lit z) ⋎ lit (applyTerm "IF" [x, y, z])

def axiomGates : List (String × Formula) :=
  ("DEFINITION-OF-NOT", definitionOfNot) :: SecondSwitch.axiomGates

def theoremGates : List (String × Formula) :=
  [("CLAUSE.THEOREM-STANDARDIZE-EQUAL-NIL-X", standardizeNil "EQUAL" true),
   ("CLAUSE.THEOREM-STANDARDIZE-EQUAL-X-NIL", standardizeNil "EQUAL" false),
   ("CLAUSE.THEOREM-STANDARDIZE-IFF-NIL-X", standardizeNil "IFF" true),
   ("CLAUSE.THEOREM-STANDARDIZE-IFF-X-NIL", standardizeNil "IFF" false),
   ("CLAUSE.THEOREM-AUX-SPLIT-POSITIVE", auxSplit false),
   ("CLAUSE.THEOREM-AUX-SPLIT-NEGATIVE", auxSplit true),
   ("CLAUSE.CASES-LEMMA",
     ∼((x ≐ nilTerm) ⋎ (a ≐ y)) ⋎ ∼(nonNil x ⋎ (a ≐ z)) ⋎ (a ≐ applyTerm "IF" [x, y, z])),
   ("THEOREM-IF-REDUX-NIL", ifReduxNil),
   ("RW.CREWRITE-RULE-LEMMA", ∼(applyTerm "IFF" [x, trueTerm] ≐ trueTerm) ⋎ (notTerm x ≐ nilTerm)),
   ("THEOREM-IF-WHEN-SAME", ∼(y ≐ z) ⋎ (applyTerm "IF" [x, y, z] ≐ y))] ++
  SecondSwitch.theoremGates

def wrapperGate (ctx : Context) : Bool :=
  axiomGates.all (fun (_, f) => decide (f ∈ ctx.axioms)) &&
  theoremGates.all (fun (_, f) => decide (f ∈ ctx.theorems)) &&
  SecondSwitch.primitiveArities.all (fun (name, count) => Admission.arity ctx name count)

end Silmaril.Milawa.Level4
