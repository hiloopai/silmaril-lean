module

public import Silmaril.Logic.Milawa.Admission.Defs
public import Silmaril.Logic.Milawa.Level2.Defs
public import Silmaril.Logic.Milawa.Level2.Dag.Defs
public import Silmaril.Logic.Milawa.Staged.Defs

/-!
# Authorization of the first Milawa checker switch

This state starts from the Level 1 seed and admits a single checker replacement.
The replacement uses the native witness-producing Level 2 implementation.
-/

@[expose] public section

namespace Silmaril.Milawa.FirstSwitch

def candidate : String := "LEVEL2.PROOFP"
def flagChecker : String := "LEVEL2.FLAG-PROOFP"
def formals : List String := ["X", "AXIOMS", "THMS", "ATBL"]

/-- The source wrapper has this translated term and corresponding raw object. -/
def body : Term :=
  .call flagChecker (.ofList (.quote (.symbol "PROOF") :: formals.map Term.var))

/-- Raw body of the recursive delegate from the pinned Level 2 book. -/
def flagBody : Object :=
  let args := formals.map Object.symbol
  let x := Object.symbol "X"
  let proof := Object.application "QUOTE" [.symbol "PROOF"]
  let list := Object.application "QUOTE" [.symbol "LIST"]
  let recur := fun flag input => Object.application flagChecker (flag :: input :: args.drop 1)
  .application "IF"
    [.application "EQUAL" [.symbol "FLAG", proof],
      .application "AND" [.application "LEVEL2.STEP-OKP" args,
        recur list (.application "LOGIC.SUBPROOFS" [x])],
      .application "IF" [.application "CONSP" [x],
        .application "AND" [recur proof (.application "CAR" [x]),
          recur list (.application "CDR" [x])],
        .symbol "T"]]

/-- The source dispatcher generated from the same ordered tags, retaining
the source recognizer calls and its original Level 1 fallback. -/
def stepBody : Object :=
  let x := Object.symbol "X"
  let atbl := Object.symbol "ATBL"
  let method := Object.symbol "METHOD"
  let binding := Object.list [method, Object.application "LOGIC.METHOD" [x]]
  let branches := Level2.rules.map fun rule =>
    let test := Object.application "EQUAL"
      [method, Object.application "QUOTE" [.symbol rule.name]]
    let result := Object.application (rule.name ++ "-OKP") [x, atbl]
    Object.list [test, result]
  let fallback := Object.list
    [.symbol "T", Object.application "LOGIC.APPEAL-STEP-OKP" (formals.map Object.symbol)]
  .application "LET" [.list [binding], .application "COND" (branches ++ [fallback])]

/-- Both delegate bodies must be present in the actual admitted source history. -/
def hasPinnedDelegateBodies (history : Admission.State) : Bool :=
  history.definitions.lookup flagChecker == some (.function ("FLAG" :: formals) flagBody) &&
    history.context.arities.lookup flagChecker == some 5 &&
    history.definitions.lookup "LEVEL2.STEP-OKP" == some (.function formals stepBody) &&
    history.context.arities.lookup "LEVEL2.STEP-OKP" == some 4

def definitionPath : String := "Proofs/level2/admit-level2.proofp.proofs"

/-- Preserve the original command datum and its optional path and separately
scoped proof datum. The storage layer preserves the original command bytes. -/
structure RawCommand where
  header : Object
  path : Option String
  proof : Option Object
  deriving DecidableEq, Repr

def RawCommand.statement (raw : RawCommand) : Option Object :=
  match raw.header with
  | .cons (.symbol "VERIFY") (.cons (.symbol _) (.cons result (.symbol "NIL"))) => some result
  | _ => none

def RawCommand.exactConclusion (raw : RawCommand) : Bool :=
  match raw.statement, raw.path, raw.proof with
  | some statement, some _, some appeal => statement == appeal.cdr.car
  | _, _, _ => false

/-- The nonrecursive source DEFINE includes a NIL measure, T inlining hint,
the original termination path, and an empty termination proof list. -/
def definitionCommand : RawCommand :=
  ⟨.application "DEFINE"
      [.symbol candidate, .list (formals.map Object.symbol), body.toObject, .nil, .symbol "T"],
    some definitionPath, some .nil⟩

def RawCommand.isCandidateDefinition (raw : RawCommand) : Bool :=
  raw == definitionCommand

def RawCommand.isFidelity (raw : RawCommand) (name : String) : Bool :=
  raw.statement == some (Staged.fidelity name).toObject

/-- The translated wrapper is checked alongside its original raw record. -/
def CandidateDefinition (event : Admission.DefineEvent) : Prop :=
  event.name = candidate ∧ event.formals = formals ∧
    event.rawBody = body.toObject ∧ event.body = body

instance (event : Admission.DefineEvent) : Decidable (CandidateDefinition event) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

inductive Active where
  | predecessor
  | level2
  deriving DecidableEq, Repr

/-- A receipt contains the original record and kernel-checked evidence that its
event passed predecessor admission. The proof fields are erased at runtime. -/
structure DefinitionReceipt where
  raw : RawCommand
  event : Admission.DefineEvent
  exactRecord : raw.isCandidateDefinition = true
  pinned : CandidateDefinition event
  checked : ∃ before after, (Admission.Event.define event).admit before = .ok after

structure FidelityReceipt where
  raw : RawCommand
  event : VerifyEvent
  exactFormula : raw.isFidelity candidate = true
  exactConclusion : raw.exactConclusion = true
  statement : event.statement = Staged.fidelity candidate
  checked : ∃ before after, (Admission.Event.verify event).admit before = .ok after

structure State where
  history : Admission.State
  active : Active := .predecessor
  candidateRecord : Option DefinitionReceipt := none
  fidelityRecord : Option FidelityReceipt := none

/-- The caller supplies the initial theory. The theorem table and both receipts
begin empty. The executable obtains the initial theory from pinned source data. -/
def State.initial (seed : Admission.State) : State :=
  { history := { seed with context := { seed.context with theorems := [] } } }

def State.check (state : State) (appeal : Appeal) : Bool :=
  match state.active with
  | .predecessor => appeal.check state.history.context
  | .level2 => Level2.checked state.history.context appeal

/-- Baseline admission returns its evidence in an erased field. -/
abbrev CheckedAdmission (event : Admission.Event) (history : Admission.State) :=
  Except String { next : Admission.State // event.admit history = .ok next }

def admitBaseline (event : Admission.Event) (history : Admission.State) :
    CheckedAdmission event history :=
  match checked : event.admit history with
  | .error reason => .error reason
  | .ok next => .ok ⟨next, checked⟩

/-- Record the original predecessor evidence from the same checked transition
that supplies the next history. -/
def State.admitPredecessorWith (state : State) (raw : RawCommand) (event : Admission.Event)
    (check : (entry : Admission.Event) → (history : Admission.State) → CheckedAdmission entry history) :
    Except String { next : State // event.admit state.history = .ok next.history } := do
  if state.active != .predecessor then throw "expected the active predecessor checker"
  match kind : event with
  | .verify verification => do
    if exact : raw.exactConclusion = true then
      let ⟨history, checked⟩ ← check (.verify verification) state.history
      let next := { state with history }
      if fidelity : raw.isFidelity candidate = true ∧
          verification.statement = Staged.fidelity candidate then
        let receipt : FidelityReceipt :=
          ⟨raw, verification, fidelity.1, exact, fidelity.2, ⟨_, _, checked⟩⟩
        return ⟨{ next with fidelityRecord := some receipt }, by simpa only [kind] using checked⟩
      else return ⟨next, by simpa only [kind] using checked⟩
    else throw "VERIFY raw conclusion differs from the statement"
  | .define definition => do
    let ⟨history, checked⟩ ← check (.define definition) state.history
    let next := { state with history }
    if pinned : raw.isCandidateDefinition = true ∧ CandidateDefinition definition then
      let receipt : DefinitionReceipt := ⟨raw, definition, pinned.1, pinned.2, ⟨_, _, checked⟩⟩
      return ⟨{ next with candidateRecord := some receipt }, by simpa only [kind] using checked⟩
    else return ⟨next, by simpa only [kind] using checked⟩
  | .skolem witness => do
    let ⟨history, checked⟩ ← check (.skolem witness) state.history
    return ⟨{ state with history }, by simpa only [kind] using checked⟩

def State.admit (state : State) (raw : RawCommand) (event : Admission.Event) :
    Except String State := do
  match state.active, event with
  | .predecessor, _ => (state.admitPredecessorWith raw event admitBaseline).map Subtype.val
  | .level2, .verify verification =>
    let ctx := state.history.context
    if !raw.exactConclusion || verification.statement != verification.appeal.conclusion then
      throw "VERIFY conclusion differs from the statement"
    if !verification.statement.wellFormed (Admission.arity ctx) then
      throw "VERIFY statement has invalid syntax or arity"
    if !state.check verification.appeal then throw "VERIFY has no checked Level 1 witness"
    let theorems := Admission.insertFormula verification.statement ctx.theorems
    return { state with history := { state.history with context := { ctx with theorems } } }
  | .level2, .define definition =>
    let history ← definition.admit state.history (fun ctx proofs => proofs.all (Level2.checked ctx))
    return { state with history }
  | .level2, .skolem witness =>
    return { state with history := ← witness.admit state.history }

def State.admitDagVerify (state : State) (raw : RawCommand) (statement : Formula)
    (dag : Level2.Dag) : Except String State :=
  let ctx := state.history.context
  if state.active ≠ .level2 then .error "proof graph requires the active Level 2 checker"
  else if !raw.exactConclusion then .error "VERIFY raw conclusion differs from the statement"
  else if !statement.wellFormed (Admission.arity ctx) then
    .error "VERIFY statement has invalid syntax or arity"
  else if dag.check ctx ≠ some [statement] then .error "VERIFY has no checked Level 1 witness"
  else
    let theorems := Admission.insertFormula statement ctx.theorems
    .ok { state with history := { state.history with context := { ctx with theorems } } }

def State.admitDagDefine (state : State) (definition : Admission.DefineEvent)
    (dag : Level2.Dag) : Except String State :=
  if state.active ≠ .level2 then .error "proof graph requires the active Level 2 checker"
  else match dag.claims with
  | none => .error "invalid termination proof graph root"
  | some claims =>
    (definition.admitWith state.history claims (fun ctx => decide (dag.check ctx = some claims))).map
      fun history => { state with history }

def State.switch (state : State) (name : String) : Except String State :=
  if state.active ≠ .predecessor then .error "only the first switch is supported"
  else if name ≠ candidate then .error "unsupported first-switch candidate"
  else if state.history.context.arities.lookup name ≠ some 4 then
    .error "first-switch candidate does not have arity four"
  else if state.history.definitions.lookup name = some (.function formals body.toObject) ∧
      state.candidateRecord.isSome = true then
    if state.fidelityRecord.isSome = true ∧ Staged.fidelity name ∈ state.history.context.theorems then
      .ok { state with active := .level2 }
    else .error "the exact fidelity formula has not been verified by the predecessor"
  else .error "missing checked DEFINE of the pinned candidate body"

end Silmaril.Milawa.FirstSwitch
