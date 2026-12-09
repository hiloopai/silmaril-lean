module

public import Silmaril.Languages.Starlark.Functions.Arguments.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Print

open Lists

/-- Failures in preparing a single print event, before any output delivery.
Expansion failures belong to ordinary call preparation, not this binder. -/
inductive Fault where
  | unexpectedKeyword (name : String)
  | duplicateSeparator
  | separatorType (value : Lists.Value)
  | argumentLimit (supplied : Nat)
  | rendering (error : Error)
  deriving Repr

/-- Ordered binding of the only keyword. Explicit `None` is not omission.
All positionals are payload, even when there is exactly one. -/
def bindSeparator : Option (Array UInt8) → List (String × Lists.Value) → Except Fault (Array UInt8)
  | seen, [] => .ok (seen.getD #[32])
  | seen, (name, value) :: more =>
    if name ≠ "sep" then .error (.unexpectedKeyword name)
    else if seen.isSome then .error .duplicateSeparator
    else match value.stringBytes? with
      | none => .error (.separatorType value)
      | some bytes => bindSeparator (some bytes) more

/-- Top-level text and bytes go to the same raw payload stream. The checked
Go repr plan handles the remainder, including quotation inside aggregates. -/
def argumentTask (value : Lists.Value) : RenderTask :=
  match value with
  | .bytes bytes => .emit (.bytes bytes)
  | _ => match value.stringBytes? with
    | some bytes => .emit (.bytes bytes)
    | none => .visit aggregateRenderDepth [] value

def schedule (sep : Array UInt8) : List Lists.Value → List RenderTask
  | [] => []
  | first :: rest => argumentTask first :: rest.flatMap (fun value => [.emit (.bytes sep), argumentTask value])

/-- The whole message shares a work and byte allowance. The bound on
positionals is a checked profile limit, not a restriction in Go. -/
def argumentLimit : Nat := 1024

def pack (pieces : List FormatPiece) : Except Fault (Array UInt8) :=
  if aggregateRenderWork < (pieces.map quoteInputSize).sum then .error (.rendering .renderWorkLimit)
  else ((checkSequenceSize (pieces.map FormatPiece.size).sum).mapError Fault.rendering).map
    (fun _ => (pieces.flatMap FormatPiece.contents).toArray)

/-- Construct one uninterpreted callback payload from the reached heap.
This API does not resolve `print`, deliver an event, or run IO. An empty
payload is distinct from a failure; it would still be one callback. -/
def prepare (heap : Heap) (actual : Actual) : Except Fault (Array UInt8) := do
  let sep ← bindSeparator none actual.keywords
  if actual.positional.length > argumentLimit then .error (.argumentLimit actual.positional.length)
  else do
    let pieces ← (scanAggregate heap .repr aggregateRenderWork (schedule sep actual.positional) []).mapError Fault.rendering
    pack pieces

/-- Read-only bridge to the call boundary. The input state is retained even
when binding or rendering refuses; no callback has been delivered. -/
def prepareAt (actual : Actual) (state : State) : Except Fault (Array UInt8) × State :=
  (prepare state.heap actual, state)

end Silmaril.Languages.Starlark.Functions.Builtins.Print
