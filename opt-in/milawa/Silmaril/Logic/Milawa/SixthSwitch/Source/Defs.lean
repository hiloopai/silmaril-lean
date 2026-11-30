module

public import Silmaril.Logic.Milawa.FifthSwitch.Source.Defs
public import Silmaril.Logic.Milawa.Level7.Defs

public section

namespace Silmaril.Milawa.SixthSwitch

def candidate : String := "LEVEL7.PROOFP"
def stepChecker : String := "LEVEL7.STEP-OKP"
def flagChecker : String := "LEVEL7.FLAG-PROOFP-AUX"
def proofDelegate : String := "LEVEL7.PROOFP-AUX"
def listDelegate : String := "LEVEL7.PROOF-LISTP-AUX"
def recognizer : String := "CLAUSE.SPLIT-BLDR-OKP"

def wrapperGate := FifthSwitch.wrapperGate

private abbrev app := Object.application
private abbrev sym := Object.symbol
private def quoteName (name : String) : Object := app "QUOTE" [sym name]
private def equal (a b : Object) : Object := app "EQUAL" [a, b]
private abbrev formals := SecondSwitch.formals

def stepBody : Object :=
  let method := sym "METHOD"
  let binding := Object.list [method, app "LOGIC.METHOD" [sym "X"]]
  let branch := Object.list [equal method (quoteName Level7.split), app recognizer [sym "X", sym "ATBL"]]
  let fallback := Object.list [sym "T", app Level7.fallback (formals.map sym)]
  app "LET" [.list [binding], app "COND" [branch, fallback]]

private def rename (names : List (String × String)) : Object → Object
  | .cons a b => .cons (rename names a) (rename names b)
  | .symbol name => .symbol ((names.lookup name).getD name)
  | other => other

def flagBody : Object :=
  rename [(FifthSwitch.flagChecker, flagChecker), (FifthSwitch.stepChecker, stepChecker)] FifthSwitch.flagBody

def wrapperBody : Object :=
  rename [(FifthSwitch.proofDelegate, proofDelegate)] FifthSwitch.wrapperBody

def splitRecognizer : Object :=
  let field := fun (name function : String) => Object.list [sym name, app function [sym "X"]]
  let fields := [field "METHOD" "LOGIC.METHOD", field "CONCLUSION" "LOGIC.CONCLUSION",
    field "SUBPROOFS" "LOGIC.SUBPROOFS", field "EXTRAS" "LOGIC.EXTRAS"]
  let lift := sym "LIFTP"
  let liftLimit := sym "LIFTLIMIT"
  let splitLimit := sym "SPLITLIMIT"
  let clause := sym "CLAUSE"
  let extras := sym "EXTRAS"
  let item := fun name index => Object.list [name, app index [extras]]
  let items := [item lift "FIRST", item liftLimit "SECOND", item splitLimit "THIRD", item clause "FOURTH"]
  let residual := app "CDR" [app "CLAUSE.SPLIT" [lift, liftLimit, splitLimit, clause]]
  let require := app "AND" [app "NATP" [liftLimit], app "NATP" [splitLimit],
    app "LOGIC.TERM-LISTP" [clause], app "LOGIC.TERM-LIST-ATBLP" [clause, sym "ATBL"],
    app "TRUE-LISTP" [clause], app "CONSP" [clause],
    equal (sym "CONCLUSION") (app "CLAUSE.CLAUSE-FORMULA" [clause]),
    equal (app "CLAUSE.CLAUSE-LIST-FORMULAS" [residual]) (app "LOGIC.STRIP-CONCLUSIONS" [sym "SUBPROOFS"])]
  app "LET" [.list fields, app "AND" [equal (sym "METHOD") (quoteName Level7.split),
    app "TUPLEP" [.nat 4, extras], app "LET" [.list items, require]]]

private def entryPoints : List (String × List String × Object) :=
  let alias := fun flag => app flagChecker (quoteName flag :: formals.map sym)
  [(stepChecker, formals, stepBody),
   (flagChecker, "FLAG" :: formals, flagBody),
   (proofDelegate, formals, alias "PROOF"),
   (listDelegate, formals, alias "LIST"),
   (candidate, formals, wrapperBody),
   (recognizer, ["X", "ATBL"], splitRecognizer),
   (Level7.fallback, formals, FifthSwitch.stepBody)]

def requiredArities : ArityTable :=
  (entryPoints.map fun (name, args, _) => (name, args.length)) ++
  [("CLAUSE.FAST-CLEAN-PART1", 2), ("CLAUSE.FAST-CLEAN-CLAUSES", 1), ("CLAUSE.SPLIT", 4),
   ("CLAUSE.SIMPLE-SPLIT", 1), ("CLAUSE.AUX-SPLIT", 2), ("CLAUSE.CLAUSE-FORMULA", 1),
   ("CLAUSE.OBVIOUS-TERMP", 1)]

/-- Source file digests pin the exact records. These checks bind their
formal lists, arities and raw bodies to the admitted live definitions. -/
def hasPinnedBodies (expected : List (String × Admission.DefinitionKey))
    (history : Admission.State) : Bool :=
  expected.length == requiredArities.length &&
  requiredArities.all (fun (name, count) =>
    match expected.lookup name with
    | some (.function args body) =>
      args.length == count && history.definitions.lookup name == some (.function args body) &&
        Admission.arity history.context name count
    | _ => false) &&
  entryPoints.all (fun (name, args, body) =>
    history.definitions.lookup name == some (.function args body))

end Silmaril.Milawa.SixthSwitch
