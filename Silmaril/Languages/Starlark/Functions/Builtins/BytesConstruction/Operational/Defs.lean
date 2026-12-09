module

public import Silmaril.Languages.Starlark.Functions.Builtins.BytesConstruction.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists Lists.Iteration

/-- Use canonical UTF-8 prefixes and one-byte replacement steps from the
rune judgment. The output list is in source order, without an accumulator. -/
inductive TranscodesBytes : RuneCursor → List UInt8 → Prop where
  | eof {cursor} : RuneSteps cursor none → TranscodesBytes cursor []
  | step {cursor rest c tail} : RuneSteps cursor (some (c, rest)) → TranscodesBytes rest tail →
      TranscodesBytes cursor (String.utf8EncodeChar c ++ tail)

inductive ReadsByte (index : Nat) : Lists.Value → Except Error UInt8 → Prop where
  | integer {i : Int} : 0 ≤ i → i ≤ 255 → ReadsByte index (.scalar (.int i)) (.ok i.toNat.toUInt8)
  | below {i : Int} : i < 0 → ReadsByte index (.scalar (.int i)) (.error (.bytesElementRange index i))
  | above {i : Int} : 255 < i → ReadsByte index (.scalar (.int i)) (.error (.bytesElementRange index i))
  | type {value} : (∀ i : Int, value ≠ .scalar (.int i)) →
      ReadsByte index value (.error (.bytesElementType index value))

/-- A fault has no suffix premise; the frontier case tests EOF without
acquiring another value. The index counts reached elements, not bytes of UTF-8. -/
inductive ScansBytes : Nat → Cursor → Nat → Except Error (List UInt8) → Prop where
  | done {fuel cursor index} : cursor.exhausted = true → ScansBytes fuel cursor index (.ok [])
  | cutoff {cursor index} : cursor.exhausted = false → ScansBytes 0 cursor index (.error (.bytesWorkLimit index))
  | fault {fuel cursor rest index value error} : cursor.advance = some (value, rest) →
      ReadsByte index value (.error error) → ScansBytes (fuel + 1) cursor index (.error error)
  | step {fuel cursor rest index value byte tail} : cursor.advance = some (value, rest) →
      ReadsByte index value (.ok byte) → ScansBytes fuel rest (index + 1) tail →
      ScansBytes (fuel + 1) cursor index (tail.map (byte :: ·))

/-- Outcomes are indexed by the already reached state. Acquisition needs
no new cell; successful and failed cursor walks publish no partial payload. -/
inductive BuildsBytes (state : State) : Lists.Value → Outcome Lists.Value → Prop where
  | binary {payload} : BuildsBytes state (.bytes payload) (.ok (.bytes payload) state)
  | text {text} : BuildsBytes state (.string text) (.ok (.bytes text.toUTF8.data) state)
  | raw {raw bytes} : TranscodesBytes ⟨⟨raw.bytes⟩, 0⟩ bytes →
      BuildsBytes state (.rawString raw) (.ok (.bytes bytes.toArray) state)
  | elems {payload out} : ScansBytes bytesSequenceLimit (BytesElems.cursor payload) 0 out →
      BuildsBytes state (.bytesElems payload) (fromExcept (out.map fun bytes => .bytes bytes.toArray) state)
  | unsupported {source} : source.bytes? = none → source.stringBytes? = none → bytesSequence source = false →
      (∀ payload, source ≠ .bytesElems payload) → BuildsBytes state source (.error (.builtinType .bytesConvert source) state)
  | acquisitionFault {source error} : bytesSequence source = true →
      acquireIterator source state = .error error state → BuildsBytes state source (.error error state)
  | sequence {source guard cursor out} : bytesSequence source = true →
      acquireIterator source state = .ok (guard, cursor) state → ScansBytes bytesSequenceLimit cursor 0 out →
      BuildsBytes state source (fromExcept (out.map fun bytes => .bytes bytes.toArray) state)

inductive BytesCalls (state : State) : Actual → Outcome Lists.Value → Prop where
  | keyword {positional name value rest} :
      BytesCalls state ⟨positional, (name, value) :: rest⟩ (.error (.builtinKeyword .bytesConvert name) state)
  | arity {positional : List Lists.Value} : positional.length ≠ 1 →
      BytesCalls state ⟨positional, []⟩ (.error (.builtinArity .bytesConvert 1 1 positional.length) state)
  | build {value out} : BuildsBytes state value out → BytesCalls state ⟨[value], []⟩ out

end Silmaril.Languages.Starlark.Functions.Builtins
