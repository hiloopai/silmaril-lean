module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringQuote.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.BinaryRepr

open Lists

/-- The pinned Go bytes quote uses the same byte-preserving scanner as text
quoting, then adds the `b` prefix. This is not the replacement transcode
used by `str(bytes)`: an invalid byte gets its own lowercase `\xhh` escape. -/
def render (payload : Array UInt8) : Except Error Lists.Value := do
  let source : ByteArray := ⟨payload⟩
  checkSequenceSize (1 + quoteStringSize source)
  return Lists.Value.ofStringBytes (98 :: quoteStringBytes source).toArray

end Silmaril.Languages.Starlark.Functions.Builtins.BinaryRepr
