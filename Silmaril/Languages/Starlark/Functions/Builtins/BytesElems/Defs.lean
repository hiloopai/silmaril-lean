module

public import Silmaril.Languages.Starlark.Functions.Builtins.BinaryRepr.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Cursor.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.BytesElems

open Lists Lists.Iteration

/-- The ordinal cursor only reads raw octets. Sharing it with text
`elem_ords` does not give a bytes view the string wrapper's indexability. -/
def cursor (payload : Array UInt8) : Cursor := .stringElemOrds payload 0

/-- Only `list` materializes the view through this bounded branch. -/
def listItems (payload : Array UInt8) : Except Error (List Lists.Value) := do
  checkSequenceSize payload.size
  return (cursor payload).collect

def suffix : List UInt8 := ".elems()".toUTF8.data.toList

/-- The Go wrapper's display is the original bytes quote plus the suffix;
`str` does not transcode the payload as it would on bare bytes. -/
def render (payload : Array UInt8) : Except Error Lists.Value := do
  let source : ByteArray := ⟨payload⟩
  checkSequenceSize (1 + quoteStringSize source + suffix.length)
  return Value.ofStringBytes (98 :: (quoteStringBytes source ++ suffix)).toArray

end Silmaril.Languages.Starlark.Functions.Builtins.BytesElems
