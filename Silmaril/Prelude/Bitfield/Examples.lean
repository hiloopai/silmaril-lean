module

public import Silmaril.Prelude.Bitfield.Decl

namespace Silmaril.Bitfield.Examples

bitset_decl Control : 8 { mode : 0 + 2 { off = 0, on = 2 }, ready @ 2, _ : 3 + 5 }

example (x : UInt8) : (Control.ofWord x).toWord = x := by simp
example : (Control.mode (Control.ofWord 3)).bits = 3 := by decide
example : Control.mode ⟨0xfe⟩ = .on := by decide
example : Control.reserved (Control.mode.set ⟨0xff⟩ .off) = 0xf8 := by decide
example : Control.ready (Control.ready.set ⟨0xff⟩ false) = false := by decide

bitset_decl Status : 16 { _ : 0 + 15, active @ 15 }
bitset_decl Wide : 64 { counter : 0 + 64 }

example : Status.active ⟨0x8000⟩ = true := by decide
example : (Wide.counter ⟨0xffffffffffffffff⟩).bits = -1 := by decide
example : Native.extract (0x1234 : UInt16) (⟨4, by decide, by decide⟩ : Slice 16 8)
    = 0x23 := by decide
example : Native.replace (0x12345678 : UInt32) (⟨8, by decide, by decide⟩ : Slice 32 8)
    0x1ab = 0x1234ab78 := by decide
example : Native.put (0 : UInt64) 63 true = 0x8000000000000000 := by decide
example : (Native.mask (⟨0, by decide, by decide⟩ : Slice 64 64) : UInt64)
    = 0xffffffffffffffff := by decide
example : Native.test (0x80 : UInt8) 7 = true := by decide

/-- error: expected width 8, 16, 32 or 64 -/
#guard_msgs in
bitset_decl Bad : 7 { _ : 0 + 7 }

/-- error: expected span starting at bit 3 -/
#guard_msgs in
bitset_decl Bad : 8 { a : 0 + 3, b @ 2, _ : 3 + 5 }

/-- error: expected span starting at bit 1 -/
#guard_msgs in
bitset_decl Bad : 8 { a @ 0, _ : 2 + 6 }

/-- error: missing coverage starting at bit 7 -/
#guard_msgs in
bitset_decl Bad : 8 { _ : 0 + 7 }

/-- error: empty or out-of-bounds span -/
#guard_msgs in
bitset_decl Bad : 8 { _ : 0 + 9 }

/-- error: empty or out-of-bounds span -/
#guard_msgs in
bitset_decl Bad : 8 { a : 0 + 0, _ : 0 + 8 }

/-- error: duplicate field name -/
#guard_msgs in
bitset_decl Bad : 8 { a @ 0, a @ 1, _ : 2 + 6 }

/-- error: code does not fit field -/
#guard_msgs in
bitset_decl Bad : 8 { mode : 0 + 2 { overflow = 4 }, _ : 2 + 6 }

/-- error: overlapping, empty or out-of-bounds span -/
#guard_msgs in
example : Silmaril.Bitfield.Layout 16 := bit_layout% 16 { a @ 3, b @ 3 }

end Silmaril.Bitfield.Examples
