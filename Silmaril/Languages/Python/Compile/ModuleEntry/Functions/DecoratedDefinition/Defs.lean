module

public import Silmaril.Languages.Python.Compile.Closure.Body.Defs
public import Silmaril.Languages.Python.Core.Closure.ClassMethod.Defs
public import Silmaril.Languages.Python.Core.Module.Functions.Defs

/-! # Bounded module definition with ordered decorator phases -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.DecoratedDefinition

open Core.Closure (Heap RuntimeError Value)
open Core.Closure.Executor (CodeTable Event Fault)
open Core.Module.Functions (Session TopFunction)

inductive Operand where
  | name (key : String)
  | nullary (key : String)

def operand? (scope : Source.Scope) : Source.Expr → Option Operand
  | .name key => (globalReference? scope key).map fun _ => .name key
  | .call (.name key) [] | .callWith (.name key) [] =>
    (globalReference? scope key).map fun _ => .nullary key
  | _ => none

def check? (scope : Source.Scope) (sources : List Source.Expr) : Option (List Operand) := do
  unless !sources.isEmpty && sources.length ≤ 2 do none
  sources.mapM (operand? scope)

/-- Accept the existing fixed frame layout and, when present, its checked
immutable suffix of integer defaults. No runtime default expressions or
annotations are admitted here. -/
def signature? (scope : Source.Scope) (declaration : List Source.Parameter) :
    Option (Σ parameters : Core.Closure.Parameters (Compile.Closure.frameLayout scope),
      Option (Core.Closure.Call.PositionalDefaults parameters)) := do
  unless declaration.length ≤ 4 do none
  if let some ⟨parameters, saved⟩ := Compile.Closure.Body.savedIntDefaults? scope declaration then
    return ⟨parameters, some saved⟩
  let fixed ← (Compile.Closure.Body.checkParameters scope declaration).toOption
  return ⟨fixed.val, none⟩

structure Operations (M : Type → Type) where
  /-- A value outside the modeled call profile can still be saved by a
  plain name operand. It refuses only if actually selected for a call. -/
  read : String → M (Option Value)
  call : String → Option Value → List Value → M Value
  make : M Value

/-- Save each value before evaluating the next operand. The accumulator
is already in application order; no name is looked up a second time. -/
def collect {M : Type → Type} [Monad M] (operations : Operations M) :
    List Operand → List (String × Option Value) → M (List (String × Option Value))
  | [], saved => pure saved
  | .name name :: rest, saved => do
    let value ← operations.read name
    collect operations rest ((name, value) :: saved)
  | .nullary name :: rest, saved => do
    let callee ← operations.read name
    let value ← operations.call name callee []
    collect operations rest ((name, some value) :: saved)

/-- No publication belongs to the phase machine. Its caller receives only
one final value, or a failure with the reached source state. -/
def evaluate {M : Type → Type} [Monad M] (operations : Operations M) (decorators : List Operand) : M Value := do
  let saved ← collect operations decorators []
  let target ← operations.make
  saved.foldlM (fun value (name, callee) => operations.call name callee [value]) target

inductive Stop where
  | preparation (failure : Core.Closure.Failure)
  | construction (failure : Core.Closure.Dispatch.Failure)
  | raised (error : RuntimeError)
  | fault (error : Fault)
  | fuel

structure Reached where
  heap : Heap
  events : List Event := []
  calls : List (String × Core.Closure.Result) := []

/-- A runner only steps an already prepared invocation; it cannot change the
saved call operands or select a different continuation. -/
abbrev Runner := Core.Module.Functions.Invocation → Nat → List Event × Core.Closure.Executor.State

def ordinaryRunner (table : CodeTable) : Runner := fun invocation fuel =>
  let (events, reached) := invocation.runPrefix table fuel
  (events, reached.state)

/-- Reuse normal call entry, return and unwind, with a private continuation
slot and no temporary binding. Only an entered and settled call has a
receipt; a refusal, fuel cutoff or pre-entry error is not an entry. -/
def invokeLinked (runner : Runner) (session : Session) (fuel : Nat) (name : String)
    (callee : Value) (arguments : List Value) : EStateM Stop Reached Value := fun before =>
  let invocation := { session with heap := before.heap }.prepareCall .discard
    (.literal callee) (arguments.map .literal)
  let (events, invoked) := runner invocation fuel
  let reached := { before with events := before.events ++ events }
  match invoked with
  | .finished heap result =>
    let calls := if events.any (fun | .enter _ => true | _ => false) then
      reached.calls ++ [(name, result)] else reached.calls
    match result with
    | .ok value => .ok value { reached with heap, calls }
    | .error error => .error (.raised error) { reached with heap, calls }
  | .faulted heap _ fault => .error (.fault fault) { reached with heap }
  | .running heap .. | .delivering heap .. | .receiving heap .. => .error .fuel { reached with heap }

def invoke (runner : Runner) (session : Session) (fuel : Nat) (name : String)
    (callee : Value) (arguments : List Value) : EStateM Stop Reached Value := fun before =>
  match callee with
  | .function _ => invokeLinked runner session fuel name callee arguments before
  | .stockBuiltin .classMethod =>
    match Core.Closure.ClassMethod.construct arguments before.heap with
    | .ok wrapped heap => .ok wrapped { before with heap }
    | .error failure heap => .error (.preparation failure) { before with heap }
  | _ => .error (.preparation (if callee.scalar?.isSome then .defined .notCallable
      else .unsupportedPreparedCall)) before

def construct (table : CodeTable) (target : TopFunction)
    (moduleName : Option (Heap → Except Core.Closure.Failure (Option Value))) :
    EStateM Stop Reached Value := fun reached =>
  match Core.Closure.Dispatch.resolve table target.ref with
  | .ok _ => match moduleName with
    | none => .ok target.value reached
    | some lookup => match lookup reached.heap with
      | .error failure => .error (.preparation failure) reached
      | .ok saved =>
        let (function, heap) := Core.Closure.FunctionModule.capture reached.heap target.closure saved
        .ok (.function function) { reached with heap }
  | .error error => .error (.construction error) reached

def run (table : CodeTable) (runner : Runner) (session : Session) (fuel : Nat) (target : TopFunction)
    (decorators : List Operand) (read : Heap → String → Except Core.Closure.Failure (Option Value))
    (moduleName : Option (Heap → Except Core.Closure.Failure (Option Value)) := none) :
    EStateM.Result Stop Reached Value :=
  evaluate (M := EStateM Stop Reached) {
    read := fun name reached => match read reached.heap name with
      | .ok value => .ok value reached
      | .error failure => .error (.preparation failure) reached
    call := fun name callee arguments => match callee with
      | some value => invoke runner session fuel name value arguments
      | none => throw (.preparation .unsupportedPreparedCall)
    make := construct table target moduleName } decorators ⟨session.heap, [], []⟩

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.DecoratedDefinition
