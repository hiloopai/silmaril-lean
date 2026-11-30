module

public import Silmaril.Logic.Milawa.FourthSwitch.Source.Defs
public import Silmaril.Logic.Milawa.Level6.Defs

public section

namespace Silmaril.Milawa.FifthSwitch

def candidate : String := "LEVEL6.PROOFP"
def stepChecker : String := "LEVEL6.STEP-OKP"
def flagChecker : String := "LEVEL6.FLAG-PROOFP-AUX"
def proofDelegate : String := "LEVEL6.PROOFP-AUX"
def listDelegate : String := "LEVEL6.PROOF-LISTP-AUX"

def theoremGates : List (String × Formula) :=
  let x := Term.var "X"
  ("THEOREM-NOT-OF-NOT-UNDER-IFF", .pequal
    (Level4.applyTerm "IFF" [Level4.notTerm (Level4.notTerm x), x]) Level4.trueTerm) ::
    FourthSwitch.theoremGates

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
  let branches := Level6.dispatcher.map fun name =>
    Object.list [equal method (quoteName name), app (name ++ "-OKP") [sym "X", sym "ATBL"]]
  let fallback := Object.list [sym "T", app Level6.fallback (SecondSwitch.formals.map sym)]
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

def simpleSplitRecognizer : Object :=
  let read := fun (name field : String) => Object.list [sym name, app field [sym "X"]]
  let fields := [read "METHOD" "LOGIC.METHOD", read "CONCLUSION" "LOGIC.CONCLUSION",
    read "SUBPROOFS" "LOGIC.SUBPROOFS", read "EXTRAS" "LOGIC.EXTRAS"]
  let extras := sym "EXTRAS"
  app "LET" [.list fields, app "AND" [
    equal (sym "METHOD") (quoteName Level6.simpleSplit),
    app "LOGIC.TERM-LISTP" [extras],
    app "LOGIC.TERM-LIST-ATBLP" [extras, sym "ATBL"],
    app "CONSP" [extras],
    equal (app "CLAUSE.CLAUSE-LIST-FORMULAS" [app "CLAUSE.SIMPLE-SPLIT" [extras]])
      (app "LOGIC.STRIP-CONCLUSIONS" [sym "SUBPROOFS"]),
    equal (sym "CONCLUSION") (app "CLAUSE.CLAUSE-FORMULA" [extras])]]

private def entryPoints : List (String × List String × Object) :=
  let args := SecondSwitch.formals
  let alias := fun flag => app flagChecker (quoteName flag :: args.map sym)
  [(stepChecker, args, stepBody),
   (flagChecker, "FLAG" :: args, flagBody),
   (proofDelegate, args, alias "PROOF"),
   (listDelegate, args, alias "LIST"),
   (candidate, args, wrapperBody),
   (Level6.simpleSplit ++ "-OKP", ["X", "ATBL"], simpleSplitRecognizer),
   ("CLAUSE.SIMPLE-SPLIT", ["CLAUSE"], app "CLAUSE.AUX-SPLIT" [sym "CLAUSE", sym "NIL"]),
   (Level6.fallback, args, FourthSwitch.stepBody)]

def requiredArities : ArityTable :=
  ((entryPoints.filter fun (name, _, _) => name != Level6.fallback).map
    fun (name, args, _) => (name, args.length)) ++
  [("CLAUSE.AUX-SPLIT", 2), ("CLAUSE.SIMPLE-LIMSPLIT-BLDR-OKP", 2), ("CLAUSE.FACTOR-BLDR-OKP", 2)]

/-- Exact command pins are supplied by staging. All native bindings are
compared with the admitted history, including the current Level 5 fallback. -/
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
  Admission.arity history.context Level6.fallback SecondSwitch.formals.length &&
  entryPoints.all (fun (name, args, body) =>
    history.definitions.lookup name == some (.function args body))

end Silmaril.Milawa.FifthSwitch
