module

public import Silmaril.Languages.Starlark.Functions.Arguments.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.BytesElems.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists Lists.Iteration

/-- Validate actuals after ordinary expression evaluation and spread delivery. -/
def unpackBytes (actual : Actual) : Except Error Lists.Value :=
  match actual.keywords, actual.positional with
  | (name, _) :: _, _ => .error (.builtinKeyword .bytesConvert name)
  | [], [value] => .ok value
  | [], values => .error (.builtinArity .bytesConvert 1 1 values.length)

/-- Re-encode each decoded scalar. A malformed input step consumes one byte;
an already encoded replacement scalar consumes three. -/
def transcodeBytes (cursor : RuneCursor) : Array UInt8 := (go cursor []).toArray
where
  go (cursor : RuneCursor) (reversed : List UInt8) : List UInt8 :=
    match _read : cursor.advance with
    | none => reversed.reverse
    | some (c, rest) => go rest ((String.utf8EncodeChar c).reverse ++ reversed)
  termination_by cursor.bytesLeft
  decreasing_by exact cursor.advance_decreases _read

def bytesElement (index : Nat) : Lists.Value → Except Error UInt8
  | .scalar (.int i) =>
    if 0 ≤ i ∧ i ≤ 255 then .ok i.toNat.toUInt8 else .error (.bytesElementRange index i)
  | value => .error (.bytesElementType index value)

/-- Only reached fields are checked. At the limit an empty cursor succeeds;
a live cursor is not advanced and its next field is not checked. -/
def scanBytes : Nat → Cursor → Nat → List UInt8 → Except Error (Array UInt8)
  | 0, source, index, reversed =>
    if source.exhausted then .ok reversed.reverse.toArray else .error (.bytesWorkLimit index)
  | fuel + 1, source, index, reversed =>
    match source.advance with
    | none => .ok reversed.reverse.toArray
    | some (value, tail) => do
      let byte ← bytesElement index value
      scanBytes fuel tail (index + 1) (byte :: reversed)

/-- The constructor's private admission table, not general iterable support. -/
def bytesSequence : Lists.Value → Bool
  | .list _ | .tuple _ => true
  | _ => false

def bytesSequenceLimit : Nat := 1024

def bytesFromCursor (cursor : Cursor) : Meaning Lists.Value :=
  fromExcept ((scanBytes bytesSequenceLimit cursor 0 []).map Lists.Value.bytes)

/-- Construct only an immediate binary value. Sequence reads borrow the
ordinary cursor and retire its guard on success, element faults, and cutoff. -/
def bytesAt : Lists.Value → Meaning Lists.Value
  | .bytes payload => pure (.bytes payload)
  | .bytesElems payload => bytesFromCursor (BytesElems.cursor payload)
  | .string text => pure (.bytes text.toUTF8.data)
  | .rawString raw => pure (.bytes (transcodeBytes ⟨⟨raw.bytes⟩, 0⟩))
  | source =>
    if bytesSequence source then do
      let (guard, cursor) ← acquireIterator source
      fun state => restoreIterators state.iterators (bytesFromCursor cursor (enterIterator state guard))
    else throw (.builtinType .bytesConvert source)

def bytesCall (actual : Actual) : Meaning Lists.Value := fromExcept (unpackBytes actual) >>= bytesAt

end Silmaril.Languages.Starlark.Functions.Builtins
