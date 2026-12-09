module

public import Silmaril.Languages.Starlark.Lists.StringIndex.Defs
public import Silmaril.Languages.Starlark.Lists.StringSlice.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.BinarySubscript

/-- Binary indexing uses the shared signed byte bounds, but the one-byte
result is binary, including for NUL and non-UTF-8 bytes. -/
inductive Indexes (state : State) (source : Array UInt8) (index : Value) : Outcome Value → Prop where
  | invalid {error} : StringIndex.Bounds source.size index (.error error) →
      Indexes state source index (.error (binaryIndexError error) state)
  | byte {offset : Fin source.size} : StringIndex.Bounds source.size index (.ok offset) →
      Indexes state source index (.ok (.bytes #[source[offset.val]'(offset.isLt)]) state)

/-- Visit the byte offsets in the validated stride order without decoding or
allocating a heap cell. Neither validation nor selection edits reached state. -/
inductive Slices (state : State) (source : Array UInt8) (start stop stride : Value) : Outcome Value → Prop where
  | invalid {error} : StringSlice.Bounds source.size start stop stride (.error error) →
      Slices state source start stop stride (.error error state)
  | selected {offsets fields} : StringSlice.Bounds source.size start stop stride (.ok offsets) →
      StringSlice.Selects offsets (if offsets.step > 0 then source.toList.zipIdx else source.toList.zipIdx.reverse) fields →
      Slices state source start stop stride (.ok (.bytes fields.toArray) state)

end Silmaril.Languages.Starlark.Lists.BinarySubscript
