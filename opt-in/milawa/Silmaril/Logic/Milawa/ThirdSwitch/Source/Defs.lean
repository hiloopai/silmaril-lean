module

public import Silmaril.Logic.Milawa.Level4.Defs

public section

namespace Silmaril.Milawa.ThirdSwitch

def candidate : String := "LEVEL4.PROOFP"
def stepChecker : String := "LEVEL4.STEP-OKP"
def flagChecker : String := "LEVEL4.FLAG-PROOFP-AUX"
def proofDelegate : String := "LEVEL4.PROOFP-AUX"
def listDelegate : String := "LEVEL4.PROOF-LISTP-AUX"

private abbrev app := Object.application
private abbrev sym := Object.symbol
private def quoteName (name : String) : Object := app "QUOTE" [sym name]
private def equal (a b : Object) : Object := app "EQUAL" [a, b]

def stepBody : Object :=
  let method := sym "METHOD"
  let binding := Object.list [method, app "LOGIC.METHOD" [sym "X"]]
  let branches := Level4.dispatcher.map fun (name, args) =>
    Object.list [equal method (quoteName name), app (name ++ "-OKP") (args.map sym)]
  let fallback := Object.list [.symbol "T", app "LEVEL3.STEP-OKP" (SecondSwitch.formals.map sym)]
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
    (Level4.theoremGates.map fun (name, _) => member name "THMS")
  let arities := SecondSwitch.primitiveArities.map fun (name, count) =>
    equal (app "CDR" [app "LOOKUP" [quoteName name, sym "ATBL"]]) (.nat count)
  app "AND" (app "AND" members :: arities ++ [app proofDelegate (SecondSwitch.formals.map sym)])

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
  (Level4.dispatcher.map fun (name, args) => (name ++ "-OKP", args.length)) ++
  [("DEFINITION-OF-NOT", 0), ("CLAUSE.NEGATIVE-TERMP", 1),
    ("CLAUSE.NEGATIVE-TERM-GUTS", 1), ("CLAUSE.OBVIOUS-TERMP", 1),
    ("BUILD.EQUAL-BY-ARGS-AUX-OKP", 3), ("BUILD.DISJOINED-EQUAL-BY-ARGS-AUX-OKP", 4)]

/-- The expected raw objects are decoded from the SHA-256-verified source records.
The installed registry must contain their exact structure and checked arities. -/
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

end Silmaril.Milawa.ThirdSwitch
