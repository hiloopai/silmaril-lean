module

public import Silmaril.SSA.RVSDG.ActionScript.Defs
public import Silmaril.SSA.RVSDG.Institution.Imports.Defs

/-! # Lowering sequential actions with typed operands to numbered RVSDGs -/

@[expose] public section

namespace Silmaril.SSA.RVSDG.ActionScript.Imports

open Institution.Imports (Profile Signature)

variable {Action State Observation Fault Name : Type}

abbrev Effect (Observation Fault : Type) := ExceptT Fault (StateM (List Observation))

/-- A typed import family for a sequential step function. The operand types can
differ by name. The encoding must recover every candidate action, including
those which the step function rejects. -/
structure Adapter (Action State Observation Fault : Type) where
  Name : Type
  Operand : Name → Type
  encode : Action → Sigma Operand
  decode : (name : Name) → Operand name → Action
  decode_encode : ∀ action, decode (encode action).1 (encode action).2 = action
  step : State → Action → Except Fault (State × Observation)

variable (adapter : Adapter Action State Observation Fault)

abbrev statePorts (Name : Type) : Ports (PortType Name Unit) := [.state ()]

/-- Each named call takes the threaded state and its own typed operand bundle.
The successor state is the only vertex output. The evaluator reports the
observation or fault through its effect. -/
def signature (Name : Type) : Signature Name Unit where
  Name := Name
  profile name := ⟨[.state (), .value name], statePorts Name⟩

abbrev Adapter.Val := PortType.Val adapter.Operand (fun _ : Unit => State)

def record (result : Except Fault (State × Observation)) : Effect Observation Fault State :=
  match result with
  | .error fault => throw fault
  | .ok (next, observation) => do
    modify (observation :: ·)
    pure next

/-- Interpret a named import at its declared profile using the model step. -/
def Adapter.runNamed (name : adapter.Name) :
    Tuple adapter.Val ((signature adapter.Name).profile name).inputs →
    Effect Observation Fault (Tuple adapter.Val (statePorts adapter.Name))
  | .cons state (.cons operand .nil) => do
    let next ← record (adapter.step state (adapter.decode name operand))
    pure (.cons next .nil)

/-- Transport the named interpretation to the opcode's checked profile. -/
def Adapter.runOpcode {ins outs : Ports (PortType adapter.Name Unit)}
    (op : (signature adapter.Name).Opcode ins outs) :
    Tuple adapter.Val ins → Effect Observation Fault (Tuple adapter.Val outs) :=
  Eq.ndrec (motive := fun p : Profile adapter.Name Unit =>
    Tuple adapter.Val p.inputs → Effect Observation Fault (Tuple adapter.Val p.outputs))
    (adapter.runNamed op.val) op.property

def operandPorts (names : List Name) : Ports (PortType Name Unit) :=
  names.map .value

def entryPorts (names : List Name) : Ports (PortType Name Unit) :=
  .state () :: operandPorts names

def vertexSigs (names : List Name) : List (Ports (PortType Name Unit)) :=
  names.map fun _ => statePorts Name

/-- Bind one vertex per call. The first state comes from the region entry and
later states come from the immediately preceding vertex. Operand wires always
read the original entry, so the names need no common operand type. -/
def termFrom {args : Ports (PortType Name Unit)} :
    (names : List Name) → {past : List (Ports (PortType Name Unit))} →
    Origin args past (.state ()) →
    (∀ {t}, Port (operandPorts names) t → Port args t) →
    Term (signature Name).Opcode args past (vertexSigs names) (statePorts Name)
  | [], _, state, _ => .ret (.cons state .nil)
  | name :: rest, past, state, source =>
    (signature Name).bind name (.cons state (.cons (.arg (source .head)) .nil))
      (termFrom rest
        (.output (Lowering.lastIndex (statePorts Name) past) (Lowering.lastPort .head past))
        (fun p => source (.tail p)))

/-- Lower the names of a trace to an actual numbered graph with typed entry
ports for the initial state and the operands of all calls. -/
def lower (names : List Name) :
    Graph (signature Name).Opcode (entryPorts names) [] (vertexSigs names) (statePorts Name) :=
  (termFrom names (.arg .head) Port.tail).toGraph

def Adapter.names (actions : List Action) : List adapter.Name :=
  actions.map fun action => (adapter.encode action).1

def Adapter.operands :
    (actions : List Action) → Tuple adapter.Val (operandPorts (adapter.names actions))
  | [] => .nil
  | action :: rest => .cons (adapter.encode action).2 (operands rest)

/-- Package a model trace as the numbered graph's typed entry tuple. -/
def Adapter.input (state : State) (actions : List Action) :
    Tuple adapter.Val (entryPorts (adapter.names actions)) :=
  .cons state (adapter.operands actions)

/-- Expose observations in action order, including the successful prefix of a
faulting run. The model state is available only on success. -/
def observe (computation : Effect Observation Fault State) : List Observation × Except Fault State :=
  let (outcome, reversed) := computation.run []
  (reversed.reverse, outcome)

/-- Execute the numbered graph through the action-script bridge's evaluator.
The exception bind stops at the first fault while retaining recorded observations. -/
def Adapter.run (state : State) (actions : List Action) : List Observation × Except Fault State :=
  observe (do
    let output ← runGraph adapter.runOpcode (lower (adapter.names actions)) (adapter.input state actions)
    pure (output.get .head))

/-- Replay model steps in order. Only successful steps contribute observations.
A fault returns that prefix and the model's original diagnostic. -/
def replay (step : State → Action → Except Fault (State × Observation)) :
    State → List Action → List Observation × Except Fault State
  | state, [] => ([], .ok state)
  | state, action :: rest =>
    match step state action with
    | .error fault => ([], .error fault)
    | .ok (next, observation) =>
      let (observations, outcome) := replay step next rest
      (observation :: observations, outcome)

end Silmaril.SSA.RVSDG.ActionScript.Imports
