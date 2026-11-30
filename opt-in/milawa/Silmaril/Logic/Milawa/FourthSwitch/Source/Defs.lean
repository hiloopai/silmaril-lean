module

public import Silmaril.Logic.Milawa.Level5.Defs

public section

namespace Silmaril.Milawa.FourthSwitch

def candidate : String := "LEVEL5.PROOFP"
def stepChecker : String := "LEVEL5.STEP-OKP"
def flagChecker : String := "LEVEL5.FLAG-PROOFP-AUX"
def proofDelegate : String := "LEVEL5.PROOFP-AUX"
def listDelegate : String := "LEVEL5.PROOF-LISTP-AUX"

open Level4 (nilTerm trueTerm applyTerm)

local infix:64 " ≐ " => Formula.pequal
local infixr:55 " ⋎ " => Formula.por
local prefix:65 "∼" => Formula.pnot

private def x : Term := .var "X"
private def x₁ : Term := .var "X1"
private def x₂ : Term := .var "X2"
private def y₁ : Term := .var "Y1"
private def y₂ : Term := .var "Y2"
private def z₁ : Term := .var "Z1"
private def z₂ : Term := .var "Z2"
private def lhsIf : Term := applyTerm "IF" [x₁, y₁, z₁]

private def relate (name : String) (lhs rhs : Term) : Formula :=
  applyTerm name [lhs, rhs] ≐ trueTerm

private def specialNil (name : String) : Formula :=
  ∼(relate "IFF" x₁ nilTerm) ⋎ ∼(relate name z₁ z₂) ⋎ relate name lhsIf z₂

private def specialTrue (name : String) : Formula :=
  ∼(relate "IFF" x₁ x₂) ⋎ (x₂ ≐ nilTerm) ⋎ ∼(relate name y₁ y₂) ⋎ relate name lhsIf y₂

private def branchAgreement (name : String) (then₁ then₂ else₁ else₂ lhs rhs : Term) : Formula :=
  ∼(relate "IFF" x₁ x₂) ⋎
    ∼(∼(Level4.notTerm x₂ ≐ nilTerm) ⋎ relate name then₁ then₂) ⋎
    ∼(∼(x₂ ≐ nilTerm) ⋎ relate name else₁ else₂) ⋎ relate name lhs rhs

private def combined (name : String) : Formula :=
  branchAgreement name y₁ y₂ z₁ z₂ lhsIf (applyTerm "IF" [x₂, y₂, z₂])

private def sameBranch (name : String) : Formula :=
  let y := Term.var "Y"
  let z := Term.var "Z"
  let w := Term.var "W"
  branchAgreement name y w z w (applyTerm "IF" [x₁, y, z]) w

/-- Eleven Level 5 gates, in wrapper order. The original VERIFY records
are 57, 56, 55, 65–68, 61, 64, 69 and 70. -/
def theoremGates : List (String × Formula) :=
  [("RW.EQTRACE-CONTRADICTION-LEMMA1", ∼(relate "IFF" nilTerm trueTerm)),
   ("THEOREM-NOT-X-AND-X-UNDER-IFF", applyTerm "IFF" [Level4.notTerm x, x] ≐ nilTerm),
   ("THEOREM-INEQUALITY-OF-NOT-X-AND-X", ∼(Level4.notTerm x ≐ x)),
   ("RW.THEOREM-IFF-IMPLIES-EQUAL-IF-SPECIALCASE-NIL", specialNil "EQUAL"),
   ("RW.THEOREM-IFF-IMPLIES-IFF-IF-SPECIALCASE-NIL", specialNil "IFF"),
   ("RW.THEOREM-IFF-IMPLIES-EQUAL-IF-SPECIALCASE-T", specialTrue "EQUAL"),
   ("RW.THEOREM-IFF-IMPLIES-IFF-IF-SPECIALCASE-T", specialTrue "IFF"),
   ("RW.THEOREM-IFF-IMPLIES-EQUAL-IF-COMBINED", combined "EQUAL"),
   ("RW.THEOREM-IFF-IMPLIES-IFF-IF-COMBINED", combined "IFF"),
   ("RW.THEOREM-EQUAL-OF-IF-X-Y-Y", sameBranch "EQUAL"),
   ("RW.THEOREM-IFF-OF-IF-X-Y-Y", sameBranch "IFF")] ++ Level4.theoremGates

/-- The typed arity table is already a list of pairs, so it satisfies the source
`MAPP` conjunct. The remaining conjuncts check the exact wrapper hypotheses. -/
def wrapperGate (ctx : Context) : Bool :=
  Level4.axiomGates.all (fun (_, f) => decide (f ∈ ctx.axioms)) &&
  theoremGates.all (fun (_, f) => decide (f ∈ ctx.theorems)) &&
  SecondSwitch.primitiveArities.all (fun (name, count) => Admission.arity ctx name count)

private abbrev app := Object.application
private abbrev sym := Object.symbol
private def quoteName (name : String) : Object := app "QUOTE" [sym name]
private def equal (a b : Object) : Object := app "EQUAL" [a, b]

def stepBody : Object :=
  let method := sym "METHOD"
  let binding := Object.list [method, app "LOGIC.METHOD" [sym "X"]]
  let branches := Level5.dispatcher.map fun (name, args) =>
    Object.list [equal method (quoteName name), app (name ++ "-OKP") (args.map sym)]
  let fallback := Object.list [sym "T", app "LEVEL4.STEP-OKP" (SecondSwitch.formals.map sym)]
  app "LET" [.list [binding], app "COND" (branches ++ [fallback])]

def flagBody : Object :=
  let args := SecondSwitch.formals.map sym
  let x := sym "X"
  let call := fun flag value => app flagChecker (quoteName flag :: value :: args.drop 1)
  app "IF"
    [equal (sym "FLAG") (quoteName "PROOF"),
      app "AND" [app stepChecker args, call "LIST" (app "LOGIC.SUBPROOFS" [x])],
      app "IF" [app "CONSP" [x],
        app "AND" [call "PROOF" (app "CAR" [x]), call "LIST" (app "CDR" [x])], sym "T"]]

def wrapperBody : Object :=
  let member := fun name table => app "MEMBERP" [app name [], sym table]
  let members := (Level4.axiomGates.map fun (name, _) => member name "AXIOMS") ++
    (theoremGates.map fun (name, _) => member name "THMS")
  let arities := SecondSwitch.primitiveArities.map fun (name, count) =>
    equal (app "CDR" [app "LOOKUP" [quoteName name, sym "ATBL"]]) (.nat count)
  app "AND" ([app "AND" members, app "MAPP" [sym "ATBL"]] ++ arities ++
    [app proofDelegate (SecondSwitch.formals.map sym)])

private def delegates : List (String × List String × Object) :=
  let args := SecondSwitch.formals
  let alias := fun flag => app flagChecker (quoteName flag :: args.map sym)
  [(stepChecker, args, stepBody),
   (flagChecker, "FLAG" :: args, flagBody),
   (proofDelegate, args, alias "PROOF"),
   (listDelegate, args, alias "LIST"),
   (candidate, args, wrapperBody)]

def requiredArities : ArityTable :=
  (delegates.map fun (name, args, _) => (name, args.length)) ++
  (Level5.dispatcher.map fun (name, args) => (name ++ "-OKP", args.length))

/-- The expected recognizers come from the exact command pins. Rebuild the five
entry points independently and compare the admitted DEFINE structure. -/
def hasPinnedBodies (expected : List (String × Admission.DefinitionKey))
    (history : Admission.State) : Bool :=
  expected.length == requiredArities.length &&
  requiredArities.all (fun (name, count) =>
    match expected.lookup name with
    | some (.function args body) =>
      args.length == count &&
      history.definitions.lookup name == some (.function args body) &&
      Admission.arity history.context name count
    | _ => false) &&
  delegates.all (fun (name, args, body) =>
    history.definitions.lookup name == some (.function args body))

end Silmaril.Milawa.FourthSwitch
