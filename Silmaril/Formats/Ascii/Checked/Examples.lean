module

public import Silmaril.Formats.Ascii.Checked.Thms

/-! Boundary examples use kernel reduction, including NUL and DEL. -/

@[expose] public section
namespace Silmaril.Formats.Ascii.Checked.Examples

example : (Char.ofNat? 0).map Char.toByte = some 0 := by decide +kernel
example : (Char.ofNat? 127).map Char.toByte = some 127 := by decide +kernel
example : Char.ofNat? 128 = none := by decide +kernel
example : Char.ofNat? 256 = none := by decide +kernel
example : Char.ofNat? 0xD800 = none := by decide +kernel
example : Char.ofNat? 0x110000 = none := by decide +kernel
example : Char.ofChar? 'é' = none := by decide +kernel
example : Char.ofChar? 'Ā' = none := by decide +kernel
example : Char.ofByte? 0x80 = none := by decide +kernel
example : Char.ofByte? 0xFF = none := by decide +kernel

example : (Text.ofBytes? []).map Text.toChars = some [] := by decide +kernel
example : (Text.ofBytes? [0, 9, 32, 65, 127]).map Text.toBytes =
    some [0, 9, 32, 65, 127] := by decide +kernel
example : (Text.ofBytes? [0, 127]).map Text.toChars =
    some [_root_.Char.ofNat 0, _root_.Char.ofNat 127] := by decide +kernel
example : Text.ofBytes? [65, 128] = none := by decide +kernel
example : Text.ofBytes? [0xC3, 0xA9] = none := by decide +kernel
example : Text.ofString? "é" = none := by decide +kernel
example : Text.ofChars? ['A', 'Ā'] = none := by decide +kernel

-- Every accepted Unicode input is returned exactly, and its UTF-8 is the same bytes.
example {input : String} {s : Text} (h : Text.ofString? input = some s) :
    s.toString = input ∧ input.toUTF8.data.toList = s.toBytes := by
  have hv := Text.ofString?_eq_some_iff.mp h
  exact ⟨hv, hv ▸ s.utf8_toString⟩

end Silmaril.Formats.Ascii.Checked.Examples
end
