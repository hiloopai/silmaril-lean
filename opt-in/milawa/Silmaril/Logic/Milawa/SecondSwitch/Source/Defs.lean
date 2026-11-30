module

public import Silmaril.Logic.Milawa.FirstSwitch.Defs
public import Silmaril.Logic.Milawa.Level3.Defs

public section

namespace Silmaril.Milawa.SecondSwitch

def candidate : String := "LEVEL3.PROOFP"
def stepChecker : String := "LEVEL3.STEP-OKP"
def flagChecker : String := "LEVEL3.FLAG-PROOFP-AUX"
def proofDelegate : String := "LEVEL3.PROOFP-AUX"
def listDelegate : String := "LEVEL3.PROOF-LISTP-AUX"
def formals : List String := ["X", "AXIOMS", "THMS", "ATBL"]

private abbrev app := Object.application
private abbrev sym := Object.symbol
private def quoted (name : String) : Object := app "QUOTE" [sym name]
private def eq (a b : Object) : Object := app "EQUAL" [a, b]

def stepBody : Object :=
  let x := sym "X"
  let method := sym "METHOD"
  let binding := Object.list [method, app "LOGIC.METHOD" [x]]
  let branches := Level3.dispatcher.map fun name =>
    let args := if name == "BUILD.MODUS-PONENS-LIST" || name == "BUILD.DISJOINED-MODUS-PONENS-LIST"
      then [x] else [x, sym "ATBL"]
    Object.list [eq method (quoted name), app (name ++ "-OKP") args]
  let fallback := Object.list [sym "T", app "LEVEL2.STEP-OKP" (formals.map sym)]
  app "LET" [.list [binding], app "COND" (branches ++ [fallback])]

def flagBody : Object :=
  let args := formals.map sym
  let x := sym "X"
  let recur := fun flag input => app flagChecker (quoted flag :: input :: args.drop 1)
  app "IF"
    [eq (sym "FLAG") (quoted "PROOF"),
      app "AND" [app stepChecker args, recur "LIST" (app "LOGIC.SUBPROOFS" [x])],
      app "IF" [app "CONSP" [x],
        app "AND" [recur "PROOF" (app "CAR" [x]), recur "LIST" (app "CDR" [x])], sym "T"]]

private def delegateBody (flag : String) : Object :=
  app flagChecker (quoted flag :: formals.map sym)

def primitiveArities : ArityTable := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3)]

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def z : Term := .var "Z"
private def t : Term := .quote (.symbol "T")
private def nil : Term := .quote .nil
private def call (name : String) (args : List Term) : Term := .call name (.ofList args)
private def equal (a b : Term) : Term := call "EQUAL" [a, b]
private def iff (a b : Term) : Term := call "IFF" [a, b]
private def neg (a : Term) : Term := call "NOT" [a]
local infix:64 " ≐ " => Formula.pequal
local infixr:55 " ⋎ " => Formula.por
local prefix:65 "∼" => Formula.pnot

def axiomGates : List (String × Formula) :=
  [("AXIOM-EQUAL-WHEN-DIFF", (x ≐ y) ⋎ (equal x y ≐ nil)),
   ("AXIOM-EQUAL-WHEN-SAME", ∼(x ≐ y) ⋎ (equal x y ≐ t)),
   ("AXIOM-IF-WHEN-NOT-NIL", (x ≐ nil) ⋎ (call "IF" [x, y, z] ≐ y)),
   ("AXIOM-IF-WHEN-NIL", ∼(x ≐ nil) ⋎ (call "IF" [x, y, z] ≐ z)),
   ("AXIOM-REFLEXIVITY", Level3.reflexivityAxiom)]

def theoremGates : List (String × Formula) :=
  [("THEOREM-COMMUTATIVITY-OF-PEQUAL", Level3.pequalCommutativity),
   ("THEOREM-SUBSTITUTE-INTO-NOT-PEQUAL", (x ≐ y) ⋎ ∼(z ≐ x) ⋎ ∼(z ≐ y)),
   ("THEOREM-EQUAL-NIL-OR-T", (equal x y ≐ nil) ⋎ (equal x y ≐ t)),
   ("THEOREM-SYMMETRY-OF-EQUAL", equal x y ≐ equal y x),
   ("THEOREM-TRANSITIVITY-OF-EQUAL",
     ∼(equal x y ≐ t) ⋎ ∼(equal y z ≐ t) ⋎ (equal x z ≐ t)),
   ("THEOREM-REFLEXIVITY-OF-EQUAL", equal x x ≐ t),
   ("THEOREM-IFF-T-WHEN-NOT-NIL", (x ≐ nil) ⋎ (iff x t ≐ t)),
   ("THEOREM-IFF-T-WHEN-NIL", ∼(x ≐ nil) ⋎ (iff x t ≐ nil)),
   ("THEOREM-IFF-NIL-OR-T", (iff x y ≐ nil) ⋎ (iff x y ≐ t)),
   ("THEOREM-SYMMETRY-OF-IFF", iff x y ≐ iff y x),
   ("THEOREM-TRANSITIVITY-OF-PEQUAL", ∼(x ≐ y) ⋎ ∼(y ≐ z) ⋎ (x ≐ z)),
   ("THEOREM-TRANSITIVITY-OF-IFF", ∼(iff x y ≐ t) ⋎ ∼(iff y z ≐ t) ⋎ (iff x z ≐ t)),
   ("THEOREM-IFF-FROM-PEQUAL", ∼(x ≐ y) ⋎ (iff x y ≐ t)),
   ("THEOREM-IFF-FROM-EQUAL", ∼(equal x y ≐ t) ⋎ (iff x y ≐ t)),
   ("THEOREM-REFLEXIVITY-OF-IFF", iff x x ≐ t),
   ("THEOREM-NOT-WHEN-NIL", ∼(x ≐ nil) ⋎ (neg x ≐ t)),
   ("THEOREM-NOT-T-OR-NOT-NIL", ∼(x ≐ t) ⋎ ∼(x ≐ nil)),
   ("THEOREM-NOT-WHEN-NOT-NIL", (x ≐ nil) ⋎ (neg x ≐ nil)),
   ("THEOREM-IFF-WHEN-NOT-NIL", ∼(neg x ≐ nil) ⋎ (iff x t ≐ t))]

def wrapperGate (ctx : Context) : Bool :=
  axiomGates.all (fun (_, f) => decide (f ∈ ctx.axioms)) &&
  theoremGates.all (fun (_, f) => decide (f ∈ ctx.theorems)) &&
  primitiveArities.all (fun (name, arity) => Admission.arity ctx name arity)

def wrapperBody : Object :=
  let member := fun name table => app "MEMBERP" [app name [], sym table]
  let members := (axiomGates.map fun (name, _) => member name "AXIOMS") ++
    (theoremGates.map fun (name, _) => member name "THMS")
  let arities := primitiveArities.map fun (name, arity) =>
    eq (app "CDR" [app "LOOKUP" [quoted name, sym "ATBL"]]) (.nat arity)
  app "AND" (app "AND" members :: arities ++ [app proofDelegate (formals.map sym)])

private def guardBody (rule : Level3.Rule) : Object :=
  let fields := ["METHOD", "CONCLUSION", "SUBPROOFS", "EXTRAS"]
  let bindings := fields.map fun field =>
    Object.list [sym field, app ("LOGIC." ++ field) [sym "X"]]
  let result := sym "CONCLUSION"
  let child := app "LOGIC.CONCLUSION" [app "CAR" [sym "SUBPROOFS"]]
  let fmt := fun name term => eq (app "LOGIC.FMTYPE" [term]) (quoted name)
  let lhs := fun term => app "LOGIC.=LHS" [term]
  let rhs := fun term => app "LOGIC.=RHS" [term]
  let disjoined := rule == .disjoinedCommutePequal || rule == .disjoinedCommuteNotPequal
  let negative := rule == .commuteNotPequal || rule == .disjoinedCommuteNotPequal
  let part := fun formula => if disjoined then app "LOGIC.VRHS" [formula] else formula
  let equality := fun formula =>
    if negative then app "LOGIC.~ARG" [part formula] else part formula
  let shape := fun formula =>
    (if disjoined then [fmt "POR*" formula] else []) ++
    (if negative then [fmt "PNOT*" (part formula)] else []) ++
    [fmt "PEQUAL*" (equality formula)]
  let symmetry := shape result ++ shape child ++
    (if disjoined then [eq (app "LOGIC.VLHS" [result]) (app "LOGIC.VLHS" [child])] else []) ++
    [eq (lhs (equality result)) (rhs (equality child)),
      eq (rhs (equality result)) (lhs (equality child))]
  let reflexive := rule == .reflexivity
  let conditions := if reflexive then
      [app "AND" [fmt "PEQUAL*" result, eq (lhs result) (rhs result)],
        app "LOGIC.TERM-ATBLP" [lhs result, sym "ATBL"]]
    else [app "AND" symmetry]
  app "LET" [.list bindings, app "AND"
    ([eq (sym "METHOD") (quoted rule.name), eq (sym "EXTRAS") .nil,
      eq (app "LEN" [sym "SUBPROOFS"]) (.nat (if reflexive then 0 else 1))] ++ conditions)]

structure DefinitionPin where
  index : Nat
  name : String
  formals : List String
  body : Object
  measure : Object := .nil
  inlineHint : Object := .nil

def DefinitionPin.path (pin : DefinitionPin) : String :=
  "Proofs/level3/admit-" ++ pin.name.toLower ++ ".proofs"

def DefinitionPin.header (pin : DefinitionPin) : Object :=
  Object.application "DEFINE"
    [.symbol pin.name, .list (pin.formals.map Object.symbol), pin.body, pin.measure, pin.inlineHint]

def definitionPins : List DefinitionPin :=
  let guardPins := List.zipWith (fun index rule =>
    ({ index, name := rule.name ++ "-OKP", formals := ["X", "ATBL"], body := guardBody rule }
      : DefinitionPin)) [4830, 4851, 4864, 4877, 4890] Level3.rules
  let measure := app "TWO-NATS-MEASURE"
    [app "RANK" [sym "X"], app "IF"
      [eq (sym "FLAG") (quoted "PROOF"), app "QUOTE" [.nat 1], app "QUOTE" [.nat 0]]]
  guardPins ++
    [{ index := 5614, name := stepChecker, formals, body := stepBody },
     { index := 5619, name := flagChecker, formals := "FLAG" :: formals, body := flagBody, measure },
     { index := 5621, name := proofDelegate, formals, body := delegateBody "PROOF",
       inlineHint := .symbol "T" },
     { index := 5623, name := listDelegate, formals, body := delegateBody "LIST",
       inlineHint := .symbol "T" },
     { index := 5653, name := candidate, formals, body := wrapperBody }]

def hasPinnedBodies (history : Admission.State) : Bool :=
  definitionPins.all fun pin =>
    history.definitions.lookup pin.name == some (.function pin.formals pin.body) &&
    Admission.arity history.context pin.name pin.formals.length

end Silmaril.Milawa.SecondSwitch
