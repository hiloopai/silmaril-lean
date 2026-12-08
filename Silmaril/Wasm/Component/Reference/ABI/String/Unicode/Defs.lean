module

public import Silmaril.Wasm.Component.Reference.ABI.String.Defs
public import Silmaril.Formats.Unicode.UTF8.Defs
public import Silmaril.Formats.Unicode.Compact.Defs

/-!
# Canonical ABI strings as Unicode encodings

The Canonical ABI string codecs of `Silmaril.Wasm.Component.Reference.ABI.String.Defs` (a
transcription of the component-model `definitions.py` at revision `a25fc0b`) are instances of
the encoding-independent definitions of `Silmaril.Formats.Unicode`:

* `utf8` is strict UTF-8 (`UTF8.encodeChars`, `UTF8.decodeStrict`);
* `utf16` is strict UTF-16LE (`UTF16.encodeChars`, `UTF16.decode?`, `Utf16.serialize .little`):
  a lone surrogate traps, so Canonical ABI strings are scalar-value strings, not WTF-16;
* `latin1+utf16` is a `CompactString` whose tag bit is `2 ^ utf16TagBit a`.

This module only names the tag bit; the equations are in
`Silmaril.Wasm.Component.Reference.ABI.String.Unicode.Thms`.
-/

@[expose] public section

namespace Silmaril.Wasm.Component.ABI

/-- The exponent of `utf16_tag`: `utf16Tag a = 2 ^ utf16TagBit a`. -/
def utf16TagBit : AddrType → Nat
  | .i32 => 31
  | .i64 => 63

end Silmaril.Wasm.Component.ABI

end
