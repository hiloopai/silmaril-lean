module

public import Silmaril.Formats.Ascii.Thms
public import Silmaril.Formats.Utf8.Thms
public import Silmaril.Encoding.Ascii

/-!
# Checked ASCII characters and text

`Char` and `Text` carry the ASCII side condition in their values.  The only
constructors from ordinary Unicode characters, strings, and byte lists are
checked options, so a value above `0x7F` is rejected rather than truncated.
-/

@[expose] public section

namespace Silmaril.Formats.Ascii.Checked

/-- A Unicode character whose code point is an ASCII code (`00..7F`). -/
structure Char where
  value : _root_.Char
  isAscii : value.toNat < 0x80
  deriving DecidableEq, Repr

namespace Char

instance : Inhabited Char := ⟨⟨_root_.Char.ofNat 0, by decide⟩⟩

def toChar (c : Char) : _root_.Char := c.value

/-- The byte for a checked ASCII character. -/
def toByte (c : Char) : UInt8 := Silmaril.Ascii.toByte c.value

/-- Check the natural code before constructing a Unicode character or byte. -/
def ofNat? (n : Nat) : Option Char :=
  if h : n < 128 then
    some ⟨_root_.Char.ofNat n, by
      rw [Silmaril.Ascii.toNat_ofNat_of_lt (by omega)]; exact h⟩
  else none

/-- Checked conversion from a Unicode character. -/
def ofChar? (c : _root_.Char) : Option Char :=
  if h : c.toNat < 0x80 then some ⟨c, h⟩ else none

/-- Checked conversion from a byte. Bytes `80..FF` are rejected. -/
def ofByte? (b : UInt8) : Option Char :=
  if h : b.toNat < 0x80 then
    some ⟨_root_.Char.ofNat b.toNat, by
      rw [Silmaril.Ascii.toNat_ofNat_of_lt (by omega)]
      exact h⟩
  else none

@[simp] theorem toChar_value (c : Char) : c.toChar = c.value := rfl

theorem toNat_toByte (c : Char) : c.toByte.toNat = c.value.toNat := by
  exact Silmaril.Ascii.toNat_toByte (by simp [Silmaril.Ascii.isAscii, c.isAscii])

theorem ofChar?_toChar (c : Char) : ofChar? c.value = some c := by
  cases c with
  | mk value isAscii => simp [ofChar?, isAscii]

theorem ofByte?_none_of_ge {b : UInt8} (h : 0x80 ≤ b.toNat) : ofByte? b = none := by
  simp [ofByte?, Nat.not_lt.mpr h]

end Char

/-- A finite ASCII text, represented by a checked Unicode string. -/
structure Text where
  value : _root_.String
  isAscii : Silmaril.Ascii.isAsciiStr value = true
  deriving DecidableEq, Repr

namespace Text

def toChars (s : Text) : List _root_.Char := s.value.toList

def toString (s : Text) : _root_.String := s.value

def toBytes (s : Text) : List UInt8 := s.value.toList.map Silmaril.Ascii.toByte

theorem chars_ascii (s : Text) : ∀ c ∈ s.toChars, c.toNat < 128 := by
  simpa [Silmaril.Ascii.isAsciiStr, Silmaril.Ascii.isAscii, toChars] using s.isAscii

/-- Build text from already checked ASCII characters. -/
def ofList (cs : List Char) : Text :=
  ⟨_root_.String.ofList (cs.map Char.toChar), by
    simp only [Silmaril.Ascii.isAsciiStr, String.toList_ofList, List.all_map,
      List.all_eq_true, Function.comp_apply, Silmaril.Ascii.isAscii, decide_eq_true_eq]
    exact fun c _ => c.isAscii⟩

/-- The checked character list view, suitable for other ASCII storage backends. -/
def toList (s : Text) : List Char :=
  s.toChars.attach.map fun c => ⟨c.1, s.chars_ascii c.1 c.2⟩

/-- Checked conversion from an ordinary Unicode string. -/
def ofString? (s : _root_.String) : Option Text :=
  if h : Silmaril.Ascii.isAsciiStr s = true then some ⟨s, h⟩ else none

/-- Checked conversion from a list of Unicode characters. -/
def ofChars? (cs : List _root_.Char) : Option Text :=
  ofString? (_root_.String.ofList cs)

/-- Checked conversion from a list of bytes. -/
def ofBytes? (bs : List UInt8) : Option Text :=
  (Silmaril.Ascii.decode? bs).bind ofString?

@[simp] theorem toChars_value (s : Text) : s.toChars = s.value.toList := rfl

@[simp] theorem toBytes_value (s : Text) : s.toBytes = s.value.toList.map Silmaril.Ascii.toByte := rfl

end Text

end Silmaril.Formats.Ascii.Checked

end
