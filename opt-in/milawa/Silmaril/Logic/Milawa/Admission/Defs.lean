module

public import Silmaril.Logic.Milawa.Admission.Syntax

@[expose] public section

namespace Silmaril.Milawa

namespace Admission

/-- A recursive call in source order, with its enclosing IF tests (outermost first). -/
structure RecursiveCall where
  actuals : List Term
  rulers : List Term
  deriving DecidableEq, Repr

/-- Apply the source lambda substitution to both ordered components of a call. -/
def RecursiveCall.substitute (sigma : Substitution) (call : RecursiveCall) : RecursiveCall :=
  ⟨call.actuals.map (Term.substitute sigma), call.rulers.map (Term.substitute sigma)⟩

def addRuler (test : Term) (calls : List RecursiveCall) : List RecursiveCall :=
  calls.map fun call => { call with rulers := test :: call.rulers }

mutual
  /-- The source call map visits nested arguments and substitutes through lambda bodies. -/
  def callMap (name : String) : Term → List RecursiveCall
    | .var _ | .quote _ => []
    | .call "IF" (.cons test (.cons yes (.cons no .nil))) =>
      callMap name test ++ addRuler test (callMap name yes) ++
        addRuler (.call "NOT" (.cons test .nil)) (callMap name no)
    | .call target args =>
      let calls := argsCallMap name args
      if target = name then ⟨args.toList, []⟩ :: calls else calls
    | .lambdaApp formals body actuals =>
      let sigma := formals.zip actuals.toList
      argsCallMap name actuals ++ (callMap name body).map (RecursiveCall.substitute sigma)

  def argsCallMap (name : String) : Arguments → List RecursiveCall
    | .nil => []
    | .cons head tail => callMap name head ++ argsCallMap name tail
end

structure DefineEvent where
  name : String
  formals : List String
  rawBody : Object
  body : Term
  measure : Term
  appeals : List Appeal
  deriving Repr

def DefineEvent.equation (event : DefineEvent) : Formula :=
  .pequal (.call event.name (.ofList (event.formals.map Term.var))) event.body

def DefineEvent.ordinalObligation (event : DefineEvent) : Formula :=
  .pequal (.call "ORDP" (.cons event.measure .nil)) (.quote (.symbol "T"))

def DefineEvent.progressObligation (event : DefineEvent) (call : RecursiveCall) : Formula :=
  let smaller := event.measure.substitute (event.formals.zip call.actuals)
  let less := Term.call "ORD<" (.cons smaller (.cons event.measure .nil))
  (Formula.pequal less (.quote (.symbol "T"))).disjoin
    (call.rulers.map fun test => .pequal test (.quote .nil))

def DefineEvent.obligations (event : DefineEvent) : List Formula :=
  match callMap event.name event.body with
  | [] => []
  | head :: tail => event.ordinalObligation :: (head :: tail).map event.progressObligation

structure SkolemEvent where
  name : String
  bound : String
  formals : List String
  rawBody : Object
  body : Term
  deriving Repr

def SkolemEvent.witnessAxiom (event : SkolemEvent) : Formula :=
  let args := Arguments.ofList (event.formals.map Term.var)
  let choice := Term.call event.name args
  let witness := Term.lambdaApp (event.bound :: event.formals) event.body (.cons choice args)
  .por (.pequal event.body (.quote .nil)) (.pnot (.pequal witness (.quote .nil)))

/-- The source registers an erroring witness stub as a raw runtime definition. -/
def SkolemEvent.runtimeBody (event : SkolemEvent) : Object :=
  let formals := event.formals.foldr (fun var => Object.cons (.symbol var)) .nil
  let payload := [.symbol event.name, .symbol event.bound, formals, event.rawBody]
  let quoted := Object.cons (.symbol "QUOTE") (.cons (payload.foldr Object.cons .nil) .nil)
  .cons (.symbol "ERROR") (.cons quoted .nil)

/-- Runtime protection keys use the raw source objects. A measure and its proof list
are checked on each DEFINE and do not enter the runtime definition key. -/
inductive DefinitionKey where
  | reserved
  | function (formals : List String) (rawBody : Object)
  deriving DecidableEq, Repr

structure State where
  context : Context
  definitions : List (String × DefinitionKey)
  deriving DecidableEq

inductive Event where
  | verify (event : VerifyEvent)
  | define (event : DefineEvent)
  | skolem (event : SkolemEvent)
  deriving Repr

def arity (ctx : Context) (name : String) (count : Nat) : Bool :=
  ctx.arities.lookup name == some count

def validFormals (formals : List String) : Bool :=
  formals.all variableName && decide formals.Nodup

def closedOver (formals : List String) (term : Term) : Bool :=
  term.freeVars.all formals.contains

/-- A fresh logical arity may be installed for a preinstalled runtime implementation
only by its identical source definition. Existing arity entries cannot be changed. -/
def State.prepare (state : State) (name : String) (formals : List String) (key : DefinitionKey) :
    Except String State :=
  let existingArity := state.context.arities.lookup name
  let existingKey := state.definitions.lookup name
  if !functionName name then .error "invalid function name"
  else if !validFormals formals then .error "invalid or duplicate formals"
  else if existingKey.any (· != key) then .error "conflicting or protected definition"
  else if existingArity.any (fun prior => existingKey.isNone || prior != formals.length) then
    .error "existing arity cannot be changed"
  else
    let arities := if existingArity.isSome then state.context.arities
      else (name, formals.length) :: state.context.arities
    let definitions := if existingKey.isSome then state.definitions
      else (name, key) :: state.definitions
    .ok { context := { state.context with arities }, definitions }

def insertFormula (f : Formula) (fs : List Formula) : List Formula :=
  if f ∈ fs then fs else f :: fs

/-- Definition checking can use the new arity and exactly the old logical context. -/
def DefineEvent.checkWith (event : DefineEvent) (state : State) (conclusions : List Formula)
    (checkProofs : Context → Bool) : Except String State := do
  let body ← translateTerm event.rawBody
  if body ≠ event.body then throw "definition body does not match its source"
  let next ← state.prepare event.name event.formals (.function event.formals event.rawBody)
  if !(closedOver event.formals event.body && closedOver event.formals event.measure) then
    throw "definition term has a free variable outside the formals"
  if !(event.body.wellFormed (arity next.context) && event.measure.wellFormed (arity next.context)) then
    throw "definition term has invalid syntax or arity"
  if conclusions ≠ event.obligations then
    throw "wrong ordered termination conclusions"
  if !checkProofs next.context then throw "termination proof rejected"
  return next

def DefineEvent.check (event : DefineEvent) (state : State)
    (checkProofs : Context → List Appeal → Bool := Appeal.checkList) : Except String State :=
  event.checkWith state (event.appeals.map Appeal.conclusion) (fun ctx => checkProofs ctx event.appeals)

def DefineEvent.admitWith (event : DefineEvent) (state : State) (conclusions : List Formula)
    (checkProofs : Context → Bool) : Except String State := do
  let next ← event.checkWith state conclusions checkProofs
  return { next with context := { next.context with
    axioms := insertFormula event.equation state.context.axioms } }

def DefineEvent.admit (event : DefineEvent) (state : State)
    (checkProofs : Context → List Appeal → Bool := Appeal.checkList) : Except String State := do
  let next ← event.check state checkProofs
  return { next with context := { next.context with
    axioms := insertFormula event.equation state.context.axioms } }

/-- Witness bodies use the old arity table. SKOLEM carries no proof list. -/
def SkolemEvent.check (event : SkolemEvent) (state : State) : Except String State := do
  let body ← translateTerm event.rawBody
  if body ≠ event.body then throw "witness body does not match its source"
  let allVars := event.bound :: event.formals
  if !validFormals allVars then throw "invalid or duplicate bound and free variables"
  if !closedOver allVars event.body then throw "witness body has an undeclared free variable"
  if !event.body.wellFormed (arity state.context) then throw "witness body has invalid syntax or prior arity"
  state.prepare event.name event.formals (.function event.formals event.runtimeBody)

def SkolemEvent.admit (event : SkolemEvent) (state : State) : Except String State := do
  let next ← event.check state
  return { next with context := { next.context with
    axioms := insertFormula event.witnessAxiom state.context.axioms } }

/-- Semantic linkage for the operation installed by DEFINE. For a recursive definition
this requires a construction of a total operation with the displayed body behavior. -/
def DefineEvent.Realizes (event : DefineEvent) (interpret : Interpretation) : Prop :=
  ∀ values, values.length = event.formals.length →
    interpret event.name values = event.body.eval interpret (bindValues event.formals values)

/-- The chosen object must witness a non-NIL body whenever a witness exists at those inputs. -/
def SkolemEvent.Realizes (event : SkolemEvent) (interpret : Interpretation) : Prop :=
  ∀ values, values.length = event.formals.length →
    (∃ witness, event.body.eval interpret
      (bindValues (event.bound :: event.formals) (witness :: values)) ≠ .nil) →
    event.body.eval interpret
      (bindValues (event.bound :: event.formals) (interpret event.name values :: values)) ≠ .nil

def Event.admitWith (event : Event) (state : State) (checkProof : Context → Appeal → Bool)
    (checkProofs : Context → List Appeal → Bool) : Except String State :=
  match event with
  | .define event => event.admit state checkProofs
  | .skolem event => event.admit state
  | .verify event =>
    match event.applyWith state.context checkProof with
    | none => .error "VERIFY proof rejected"
    | some next =>
      -- The source theorem table stores the first successful admission of each formula.
      .ok { state with context := { next with
        theorems := insertFormula event.statement state.context.theorems } }

def Event.admit (event : Event) (state : State) : Except String State :=
  event.admitWith state Appeal.check Appeal.checkList

def Event.Realizes (event : Event) (interpret : Interpretation) : Prop :=
  match event with
  | .verify _ => True
  | .define event => event.Realizes interpret
  | .skolem event => event.Realizes interpret

end Admission
end Silmaril.Milawa
