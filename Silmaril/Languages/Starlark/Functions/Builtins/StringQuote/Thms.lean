module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringQuote.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringQuote

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

/-- The assembler agrees with the independent scalar and malformed-byte rules. -/
theorem quotedStringBytes_iff (source : ByteArray) (bytes : List UInt8) :
    QuotedStringBytes source bytes ↔ quoteStringBytes source = bytes :=
  Proofs.Languages.Starlark.Functions.Builtins.quotedStringBytes_iff source bytes

/-- The measuring pass gives the exact number of bytes before assembly. -/
theorem quoteStringSize_eq_length (source : ByteArray) :
    quoteStringSize source = (quoteStringBytes source).length :=
  Proofs.Languages.Starlark.Functions.Builtins.quoteStringSize_eq_length source

/-- The checked renderer agrees on the byte result and on the exact over-cap size. -/
theorem quotesString_iff (source : ByteArray) (out : Except Lists.Error (Array UInt8)) :
    QuotesString source out ↔ quoteString source = out :=
  Proofs.Languages.Starlark.Functions.Builtins.quotesString_iff source out

/-- The checked entry point only assembles results within the byte cap. -/
theorem quoteString_size_le {source : ByteArray} {bytes : Array UInt8}
    (checked : quoteString source = .ok bytes) : bytes.size ≤ Lists.sequenceSizeLimit := by
  cases (quotesString_iff ..).mpr checked with
  | rendered _ fits => simpa using fits

/-- Quoting produces valid UTF-8 even for a malformed source string. -/
theorem quoteString_validUTF8 {source : ByteArray} {bytes : Array UInt8}
    (checked : quoteString source = .ok bytes) : (ByteArray.mk bytes).IsValidUTF8 :=
  Proofs.Languages.Starlark.Functions.Builtins.quoteString_validUTF8 checked

end Silmaril.Languages.Starlark.Functions.Builtins
