module

public import Silmaril.Formats.Ascii.Checked.Defs
import Silmaril.Proofs.Formats.Ascii.Checked.Basic

/-!
# Checked ASCII conversion laws

Checked constructors preserve exact code points, Unicode lists, strings, and
bytes. `Text.toList`/`ofList` are mutual inverses over checked characters.
The UTF-8 laws identify both list encoding and Lean core's encoder/decoder;
`bytes_mem_language` connects the carrier to the existing ASCII language.
-/

@[expose] public section
namespace Silmaril.Formats.Ascii.Checked
namespace Char

theorem toChar_toByte (c : Char) : _root_.Char.ofNat c.toByte.toNat = c.value :=
  Silmaril.Proofs.Formats.Ascii.Checked.Char.toChar_toByte c

theorem ofByte?_toByte (c : Char) : ofByte? c.toByte = some c :=
  Silmaril.Proofs.Formats.Ascii.Checked.Char.ofByte?_toByte c

/-- A checked byte conversion succeeds exactly at the original byte. -/
theorem ofByte?_eq_some_iff {b : UInt8} {c : Char} :
    ofByte? b = some c ↔ c.toByte = b :=
  Silmaril.Proofs.Formats.Ascii.Checked.Char.ofByte?_eq_some_iff

theorem ofChar?_eq_some_iff {input : _root_.Char} {c : Char} :
    ofChar? input = some c ↔ c.toChar = input :=
  Silmaril.Proofs.Formats.Ascii.Checked.Char.ofChar?_eq_some_iff

theorem ofNat?_none_of_ge {n : Nat} (h : 128 ≤ n) : ofNat? n = none :=
  Silmaril.Proofs.Formats.Ascii.Checked.Char.ofNat?_none_of_ge h

theorem ofNat?_toNat (c : Char) : ofNat? c.value.toNat = some c :=
  Silmaril.Proofs.Formats.Ascii.Checked.Char.ofNat?_toNat c

theorem ofNat?_eq_some_iff {n : Nat} {c : Char} :
    ofNat? n = some c ↔ c.value.toNat = n :=
  Silmaril.Proofs.Formats.Ascii.Checked.Char.ofNat?_eq_some_iff

theorem ofChar?_none_of_ge {c : _root_.Char} (h : 0x80 ≤ c.toNat) :
    ofChar? c = none :=
  Silmaril.Proofs.Formats.Ascii.Checked.Char.ofChar?_none_of_ge h

end Char

namespace Text

theorem ofString?_toString (s : Text) : ofString? s.toString = some s :=
  Silmaril.Proofs.Formats.Ascii.Checked.Text.ofString?_toString s

theorem ofChars?_toChars (s : Text) : ofChars? s.toChars = some s :=
  Silmaril.Proofs.Formats.Ascii.Checked.Text.ofChars?_toChars s

theorem toChars_ofList (cs : List Char) :
    (ofList cs).toChars = cs.map Char.toChar :=
  Silmaril.Proofs.Formats.Ascii.Checked.Text.toChars_ofList cs

theorem toList_ofList (cs : List Char) : (ofList cs).toList = cs :=
  Silmaril.Proofs.Formats.Ascii.Checked.Text.toList_ofList cs

theorem ofList_toList (s : Text) : ofList s.toList = s :=
  Silmaril.Proofs.Formats.Ascii.Checked.Text.ofList_toList s

theorem ofBytes?_toBytes (s : Text) : ofBytes? s.toBytes = some s :=
  Silmaril.Proofs.Formats.Ascii.Checked.Text.ofBytes?_toBytes s

theorem ofString?_isSome_iff (s : String) :
    (ofString? s).isSome = true ↔ Silmaril.Ascii.isAsciiStr s = true :=
  Silmaril.Proofs.Formats.Ascii.Checked.Text.ofString?_isSome_iff s

theorem ofString?_eq_some_iff {input : String} {s : Text} :
    ofString? input = some s ↔ s.value = input :=
  Silmaril.Proofs.Formats.Ascii.Checked.Text.ofString?_eq_some_iff

theorem ofChars?_eq_some_iff {cs : List _root_.Char} {s : Text} :
    ofChars? cs = some s ↔ s.toChars = cs :=
  Silmaril.Proofs.Formats.Ascii.Checked.Text.ofChars?_eq_some_iff

theorem bytes_ascii (s : Text) : ∀ b ∈ s.toBytes, b.toNat < 128 :=
  Silmaril.Proofs.Formats.Ascii.Checked.Text.bytes_ascii s

theorem ofBytes?_eq_some_iff {bs : List UInt8} {s : Text} :
    ofBytes? bs = some s ↔ s.toBytes = bs :=
  Silmaril.Proofs.Formats.Ascii.Checked.Text.ofBytes?_eq_some_iff

theorem ofBytes?_isSome_iff (bs : List UInt8) :
    (ofBytes? bs).isSome = true ↔ ∀ b ∈ bs, b.toNat < 128 :=
  Silmaril.Proofs.Formats.Ascii.Checked.Text.ofBytes?_isSome_iff bs

theorem utf8_of_text (s : Text) :
    Utf8.encode s.toChars = s.toBytes :=
  Silmaril.Proofs.Formats.Ascii.Checked.Text.utf8_of_text s

theorem utf8_toString (s : Text) :
    s.toString.toUTF8.data.toList = s.toBytes :=
  Silmaril.Proofs.Formats.Ascii.Checked.Text.utf8_toString s

theorem fromUTF8_toBytes (s : Text) :
    String.fromUTF8? s.toBytes.toByteArray = some s.toString :=
  Silmaril.Proofs.Formats.Ascii.Checked.Text.fromUTF8_toBytes s

theorem bytes_mem_language (s : Text) : s.toBytes ∈ Ascii.language :=
  Silmaril.Proofs.Formats.Ascii.Checked.Text.bytes_mem_language s

end Text
end Silmaril.Formats.Ascii.Checked
end
