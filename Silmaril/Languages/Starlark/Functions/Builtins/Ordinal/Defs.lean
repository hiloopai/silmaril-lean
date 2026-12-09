module

public import Silmaril.Languages.Starlark.Lists.Iteration.Codepoints.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists Lists.Iteration

namespace Ordinal

/-- Finish a fault's exact rune count with an accumulator. Invalid UTF-8
consumes one byte per replacement, just as in the other rune consumers. -/
def countFrom (cursor : RuneCursor) (seen : Nat) : Nat :=
  match _step : cursor.advance with
  | none => seen
  | some (_, rest) => countFrom rest (seen + 1)
termination_by cursor.bytesLeft
decreasing_by exact cursor.advance_decreases _step

def text (cursor : RuneCursor) : Except Error Nat :=
  match cursor.advance with
  | none => .error (.ordTextLength 0)
  | some (rune, rest) =>
    match rest.advance with
    | none => .ok rune.toNat
    | some (_, tail) => .error (.ordTextLength (countFrom tail 2))

def binary (payload : Array UInt8) : Except Error Nat :=
  if one : payload.size = 1 then .ok (payload[0]'(by omega)).toNat
  else .error (.ordBytesLength payload.size)

end Ordinal

/-- Ordinary text decodes one rune; a binary value reads one unsigned byte.
Neither interpretation goes through the other carrier. -/
def ordResult (value : Lists.Value) : Except Error Nat :=
  match value.stringBytes?, value.bytes? with
  | some bytes, _ => Ordinal.text ⟨⟨bytes⟩, 0⟩
  | none, some payload => Ordinal.binary payload
  | none, none => .error (.builtinType .ord value)

def ordAt (value : Lists.Value) : Meaning Lists.Value :=
  fromExcept ((ordResult value).map fun ordinal => .scalar (.int ordinal))

end Silmaril.Languages.Starlark.Functions.Builtins
