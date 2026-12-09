module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Write.Defs
public import Silmaril.Languages.Starlark.Frontend.Module.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source

open Frontend.Module (IntakeError)
open Functions (Program)
open Modules (Catalog Command Published)

abbrev Result := EStateM.Result (Sum Modules.Error Rejection) State

def Result.ofCanonical {α : Type} : Modules.Result α → Result α
  | .ok value state => .ok value state
  | .error error state => .error (.inl error) state

def Result.toCanonical {α : Type} : Result α → Option (Modules.Result α)
  | .ok value state => some (.ok value state)
  | .error (.inl error) state => some (.error error state)
  | .error (.inr _) _ => none

def assign (program : Program) (seed : TextHash.Seed) (name : String)
    (expression : Functions.Lowering.Expr) (state : State) : Result Unit :=
  match Evaluator.eval program seed expression state with
  | .ok value reached => .ok () (reached.write (Modules.globalSlot name) value)
  | .error (.runtime error) reached => .error (.inl (.runtime error)) reached
  | .error (.outside reason) reached => .error (.inr reason) reached

def assignIndex (program : Program) (seed : TextHash.Seed)
    (receiver subscript rhs : Functions.Lowering.Expr) (state : State) : Result Unit :=
  match Write.eval program seed receiver subscript rhs state with
  | .ok () reached => .ok () reached
  | .error (.runtime error) reached => .error (.inl (.runtime error)) reached
  | .error (.outside reason) reached => .error (.inr reason) reached

/-- Only the last command is eligible. Prefix commands use the existing module
evaluator, which may change the heap before the terminal expression is reached. -/
def runCommands (program : Program) (host : Catalog) (seed : TextHash.Seed) :
    List Command → State → Result Unit
  | [.exec (.assignExpr name expression)], state => assign program seed name expression state
  | [.exec (.setIndexExpr receiver subscript rhs)], state => assignIndex program seed receiver subscript rhs state
  | [], state | [_], state => .error (.inr .terminalAssignment) state
  | first :: second :: rest, state =>
    match Modules.runCommand program host first state with
    | .error error reached => .error (.inl error) reached
    | .ok () reached => runCommands program host seed (second :: rest) reached

/-- Publish ordinary successes and restore caller bindings on all exits. -/
def finish (source : Modules.Source) (caller : State) : Result Unit → Result Published
  | .ok () reached => Result.ofCanonical (Modules.finish source caller (.ok () reached))
  | .error (.inl error) reached => Result.ofCanonical (Modules.finish source caller (.error error reached))
  | .error (.inr reason) reached => .error (.inr reason) (Modules.restoreThread caller reached)

def initializeModule (program : Program) (host : Catalog) (seed : TextHash.Seed) (source : Modules.Source)
    (caller : State) : Result Published :=
  match Modules.validateSource program source with
  | .error error => .error (.inl error) caller
  | .ok () => finish source caller (runCommands program host seed source.commands (Modules.enter source caller))

/-- Parse and validate the entire file using checked intake, then opt its final
assignment into a dictionary read or ordinary subscript write. This entry point uses an empty catalog. -/
def runUtf8 (seed : TextHash.Seed) (source : ByteArray) : Except IntakeError (Result Published) := do
  let parsed ← (Frontend.Module.parseUtf8 source).mapError .frontend
  let resolved ← (Modules.Resolve.resolve parsed.toCommands).mapError .validation
  return initializeModule resolved.program (fun _ => none) seed resolved.source {}

end Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source
