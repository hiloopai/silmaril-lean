module
public import Silmaril.Formats.Transport.Defs
public import Silmaril.Formats.Utf8.Defs

/-!
# Byte and text carriers as codecs

* `Transport.bytesList`: byte strings and their list view, an equivalence.
* `Transport.utf8`: strict UTF-8 between byte strings and Lean `String`s. The
  decoder is `String.fromUTF8?`, so ill-formed input (overlong forms, surrogates,
  truncated sequences, stray continuation bytes) is rejected rather than
  replaced. The encoder is total.

Their domain, image and canonicity witnesses are in `Transport.Utf8.Thms`.
-/
@[expose] public section
namespace Silmaril.Formats.Transport

/-- `Bytes` and `List UInt8` present the same octet strings. -/
def bytesListEquiv : Bytes ≃ List UInt8 where
  toFun := Bytes.toList
  invFun := Bytes.ofList
  left_inv := Bytes.ofList_toList
  right_inv := Bytes.toList_ofList

/-- The list view of byte strings, as a codec. -/
def bytesList : Codec Bytes (List UInt8) := Codec.ofEquiv bytesListEquiv

/-- Strict UTF-8: decoding with `String.fromUTF8?`, encoding with `String.toUTF8`. -/
def utf8 : Codec Bytes String :=
  Codec.ofTotal (fun bytes => String.fromUTF8? bytes.data) (fun text => ⟨text.toUTF8⟩)
    fun text => by simp [String.fromUTF8?, text.isValidUTF8]
end Silmaril.Formats.Transport
