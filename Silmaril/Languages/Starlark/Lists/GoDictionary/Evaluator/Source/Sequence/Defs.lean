module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence

open Frontend.Module (IntakeError)
open Functions (Program)
open Modules (Catalog Command Published)

def selectsRead : Functions.Lowering.Expr → Bool
  | .index .. | .compare .mem .. | .compare .notMem .. => true
  | _ => false

/-- Select a named assignment's outer read or an ordinary subscript write.
Other commands use the canonical evaluator, including compound and
augmented commands. Rejection of a selected command ends the run. -/
def runCommand (program : Program) (host : Catalog) (seed : TextHash.Seed)
    (command : Command) (state : State) : Result Unit :=
  match command with
  | .exec (.assignExpr name expression) =>
    if selectsRead expression then Source.assign program seed name expression state
    else Result.ofCanonical (Modules.runCommand program host command state)
  | .exec (.setIndexExpr receiver subscript rhs) => Source.assignIndex program seed receiver subscript rhs state
  | _ => Result.ofCanonical (Modules.runCommand program host command state)

/-- Each selected command uses the same observation and builds its snapshot
after the operands reach their current live heap. -/
def runCommands (program : Program) (host : Catalog) (seed : TextHash.Seed) :
    List Command → State → Result Unit
  | [], state => .ok () state
  | command :: rest, state =>
    match runCommand program host seed command state with
    | .error error reached => .error error reached
    | .ok () reached => runCommands program host seed rest reached

def initializeModule (program : Program) (host : Catalog) (seed : TextHash.Seed) (source : Modules.Source)
    (caller : State) : Result Published :=
  match Modules.validateSource program source with
  | .error error => .error (.inl error) caller
  | .ok () => Source.finish source caller (runCommands program host seed source.commands (Modules.enter source caller))

/-- Check the complete UTF-8 module before starting the opt-in sequence.
This entry point uses an empty import catalog. -/
def runUtf8 (seed : TextHash.Seed) (source : ByteArray) : Except IntakeError (Result Published) := do
  let parsed ← (Frontend.Module.parseUtf8 source).mapError .frontend
  let resolved ← (Modules.Resolve.resolve parsed.toCommands).mapError .validation
  return initializeModule resolved.program (fun _ => none) seed resolved.source {}

end Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence
