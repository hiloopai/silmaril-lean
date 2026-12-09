module

public import Silmaril.Languages.Starlark.Lists.Iteration.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor acquireIterator enterIterator restoreIterators)

/-- Validate yields in order. A non-string ends the scan before the next yield. -/
def collectJoinPieces (cursor : Cursor) (reversed : List (Array UInt8)) :
    Except Error (List (Array UInt8)) :=
  match _step : cursor.advance with
  | none => .ok reversed.reverse
  | some (value, rest) =>
    match value.stringBytes? with
    | some bytes => collectJoinPieces rest (bytes :: reversed)
    | none => .error (.stringJoinElementType value)
termination_by cursor.remaining
decreasing_by exact Cursor.advance_decreases _step

def joinedByteSize (separator : Array UInt8) (pieces : List (Array UInt8)) : Nat :=
  (pieces.map Array.size).sum + separator.size * (pieces.length - 1)

/-- Insert the raw separator between successive byte sequences. -/
def joinedBytes (separator : Array UInt8) : List (Array UInt8) → Array UInt8
  | [] => #[]
  | first :: rest => rest.foldl (fun out piece => (out ++ separator) ++ piece) first

/-- Check element types and exact output size before assembling the bytes.
Classify the complete result as valid text or a raw string once. -/
def stringJoinQuery (separator : Array UInt8) (cursor : Cursor) : Except Error Lists.Value := do
  let pieces ← collectJoinPieces cursor []
  checkSequenceSize (joinedByteSize separator pieces)
  return Lists.Value.ofStringBytes (joinedBytes separator pieces)

def stringJoinAt (separator : Array UInt8) (source : Lists.Value) : Meaning Lists.Value := fun state =>
  match acquireIterator source state with
  | .error error reached =>
    .error (if error = .notIterable then .builtinType (.stringJoin separator) source else error) reached
  | .ok (guard, cursor) reached =>
    restoreIterators reached.iterators
      (fromExcept (stringJoinQuery separator cursor) (enterIterator reached guard))

end Silmaril.Languages.Starlark.Functions.Builtins
