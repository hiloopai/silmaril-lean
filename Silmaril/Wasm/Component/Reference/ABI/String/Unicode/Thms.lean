module

public import Silmaril.Wasm.Component.Reference.ABI.String.Unicode.Defs
import Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode

/-!
# Canonical ABI strings as Unicode encodings: equations

The memory-independent string codecs of the Canonical ABI transcription (`a25fc0b`) are the
strict encodings of `Silmaril.Formats.Unicode`:

* tags: `utf16Tag a = 2 ^ utf16TagBit a`, and `isUtf16Tagged`, `untagUtf16`, `tagUtf16` are
  `CompactString.isTagged`, `untag` and `taggedLength`;
* `utf8Encode`/`utf8Decode?` are strict UTF-8 (`UTF8.encodeChars`, `UTF8.decodeStrict`);
  `utf16EncodeChar`, `utf16Units`, `utf16DecodeUnits?`, `unitsToBytesLE`, `bytesToUnitsLE?`,
  `utf16Encode`, `utf16Decode?` are strict UTF-16LE (`UTF16.encodeChar`, `UTF16.decode?`,
  `Utf16.serialize .little`, `Utf16.units .little`, `UTF16.decodeBytes .little`), so a lone
  surrogate traps; `latin1Decode` is `CompactString.latin1Chars`;
* **loading** `latin1+utf16` (`loadRange_latin1Utf16`, `decode_loadRange_latin1Utf16`): the tag
  bit selects the codec and the payload length, and the bytes decode as the `CompactString`
  read back by `CompactString.ofPayload?`;
* **storing** into `latin1+utf16`: `store_string_to_latin1_or_utf16`,
  `store_probably_utf16_to_latin1_or_utf16` and every `store_string_into_range` of a value
  meeting the reference's code-unit assertions return the tagged length of the *canonical*
  compact form `CompactString.encode` (Latin-1 exactly when every character is below `U+0100`).

Not covered: the bytes left in memory by `StorePlan.run` (the in-place inflate/deflate loops) are
not shown here to equal `CompactString.payload`.
-/

@[expose] public section

namespace Silmaril.Wasm.Component.ABI.Unicode

open Silmaril.Wasm (AddrType)
open Silmaril.Wasm.Component.ABI
open Silmaril.Formats.Unicode

theorem utf16Tag_eq (a : AddrType) : utf16Tag a = CompactString.tag (utf16TagBit a) :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.utf16Tag_eq a

theorem isUtf16Tagged_eq (a : AddrType) (n : Nat) :
    isUtf16Tagged a n = CompactString.isTagged (utf16TagBit a) n :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.isUtf16Tagged_eq a n

theorem untagUtf16_eq (a : AddrType) (n : Nat) :
    untagUtf16 a n = CompactString.untag (utf16TagBit a) n :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.untagUtf16_eq a n

theorem tagUtf16_eq (a : AddrType) (n : Nat) :
    tagUtf16 a n = CompactString.taggedLength (utf16TagBit a) (.utf16 (List.replicate n 0)) :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.tagUtf16_eq a n

theorem utf8Encode_eq (s : String) : utf8Encode s = UTF8.encodeChars s.toList :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.utf8Encode_eq s

theorem utf8Decode?_eq (bs : List UInt8) :
    utf8Decode? bs = (UTF8.decodeStrict bs).map String.ofList :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.utf8Decode?_eq bs

theorem utf16EncodeChar_eq (c : Char) : utf16EncodeChar c = UTF16.encodeChar c :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.utf16EncodeChar_eq c

theorem utf16Units_eq (s : String) : utf16Units s = UTF16.encodeChars s.toList :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.utf16Units_eq s

/-- The reference's strict UTF-16 decoder is `toScalars? ∘ toCodePoints`. -/
theorem utf16DecodeUnits?_eq (us : List UInt16) : utf16DecodeUnits? us = UTF16.decode? us :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.utf16DecodeUnits?_eq us

theorem unitsToBytesLE_eq (us : List UInt16) :
    unitsToBytesLE us = Silmaril.Formats.Utf16.serialize .little us :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.unitsToBytesLE_eq us

theorem bytesToUnitsLE?_eq (bs : List UInt8) :
    bytesToUnitsLE? bs = Silmaril.Formats.Utf16.units .little bs :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.bytesToUnitsLE?_eq bs

theorem utf16Encode_eq (s : String) :
    utf16Encode s = UTF16.encodeBytes .little s.toList :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.utf16Encode_eq s

theorem utf16Decode?_eq (bs : List UInt8) :
    utf16Decode? bs = (UTF16.decodeBytes .little bs).map String.ofList :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.utf16Decode?_eq bs

theorem latin1Decode_eq (bs : List UInt8) :
    latin1Decode bs = String.ofList (CompactString.latin1Chars bs) :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.latin1Decode_eq bs

theorem loadRange_latin1Utf16 (a : AddrType) (n : Nat) :
    loadRange .latin1Utf16 a n =
      ⟨.two, CompactString.payloadLength (utf16TagBit a) n,
        if CompactString.isTagged (utf16TagBit a) n then .utf16 else .latin1⟩ :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.loadRange_latin1Utf16 a n

/-- On the bytes it names, the `latin1+utf16` load decodes exactly the compact string read back
by `CompactString.ofPayload?`. -/
theorem decode_loadRange_latin1Utf16 {a : AddrType} {n : Nat} {bytes : List UInt8}
    (h : bytes.length = CompactString.payloadLength (utf16TagBit a) n) :
    (loadRange .latin1Utf16 a n).codec.decode? bytes =
      ((CompactString.ofPayload? (utf16TagBit a) n bytes).bind CompactString.decode?).map
        String.ofList :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.decode_loadRange_latin1Utf16 h

/-- `store_string_to_latin1_or_utf16` returns the tagged length of the canonical compact form. -/
theorem storeStringToLatin1OrUtf16_taggedCodeUnits (a : AddrType) (s : String) (n : Nat) :
    (storeStringToLatin1OrUtf16 a s n).taggedCodeUnits =
      CompactString.taggedLength (utf16TagBit a) (CompactString.encode s.toList) :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.storeStringToLatin1OrUtf16_taggedCodeUnits a s n

/-- `store_probably_utf16_to_latin1_or_utf16` returns the tagged length of the canonical compact
form. -/
theorem storeProbablyUtf16ToLatin1OrUtf16_taggedCodeUnits (a : AddrType) (s : String) (n : Nat) :
    (storeProbablyUtf16ToLatin1OrUtf16 a s n).taggedCodeUnits =
      CompactString.taggedLength (utf16TagBit a) (CompactString.encode s.toList) :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.storeProbablyUtf16ToLatin1OrUtf16_taggedCodeUnits a s n

/-- Every store into a `latin1+utf16` memory returns the tagged length of the canonical compact
form of the string, for values satisfying the reference's code-unit assertions. -/
theorem storeStringIntoRange_latin1Utf16_taggedCodeUnits {a : AddrType} {v : StringValue}
    (hv : v.Consistent a) :
    (storeStringIntoRange .latin1Utf16 a v).taggedCodeUnits =
      CompactString.taggedLength (utf16TagBit a) (CompactString.encode v.str.toList) :=
  Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode.storeStringIntoRange_latin1Utf16_taggedCodeUnits hv

end Silmaril.Wasm.Component.ABI.Unicode

end
