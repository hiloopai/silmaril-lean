module

public import Silmaril.Languages.Starlark.Functions.Builtins.BinaryStr.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.BytesElems.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.BinaryRepr.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists Lists.Iteration

namespace BinaryStr

/-- Decode complete input by canonical scalar prefixes, consuming one raw
byte per malformed step (the `RuneSteps` fallback). -/
inductive Decodes : RuneCursor → List Char → Prop where
  | eof {cursor} : RuneSteps cursor none → Decodes cursor []
  | next {cursor rest char chars} : RuneSteps cursor (some (char, rest)) →
      Decodes rest chars → Decodes cursor (char :: chars)

/-- The completed transcode has an ordinary text carrier, or faults with the
exact byte length of the text that would have been produced. -/
inductive Converts (payload : Array UInt8) : Except Error Lists.Value → Prop where
  | text {chars} : Decodes ⟨⟨payload⟩, 0⟩ chars → (String.ofList chars).utf8ByteSize ≤ sequenceSizeLimit →
      Converts payload (.ok (.string (String.ofList chars)))
  | oversized {chars} : Decodes ⟨⟨payload⟩, 0⟩ chars → sequenceSizeLimit < (String.ofList chars).utf8ByteSize →
      Converts payload (.error (.sequenceSizeLimit (String.ofList chars).utf8ByteSize))

end BinaryStr

inductive CallStringRenders (heap : Heap) : StringRender → Lists.Value → Except Error Lists.Value → Prop where
  | binary {payload out} : BinaryStr.Converts payload out → CallStringRenders heap .str (.bytes payload) out
  | binaryRepr {payload out} : BinaryRepr.Renders payload out → CallStringRenders heap .repr (.bytes payload) out
  | bytesElems {kind payload out} : BytesElems.Displays payload out → CallStringRenders heap kind (.bytesElems payload) out
  | other {kind value out} : (∀ payload, value ≠ .bytes payload) → (∀ payload, value ≠ .bytesElems payload) →
      HeapStringRenders heap kind value out → CallStringRenders heap kind value out

end Silmaril.Languages.Starlark.Functions.Builtins
