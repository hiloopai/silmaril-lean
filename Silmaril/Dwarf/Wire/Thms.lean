module

public import Silmaril.Dwarf.Wire.Defs

/-! # Contracts for DWARF field readers -/

public section
namespace Silmaril.Dwarf.Wire

theorem take_truncated_iff (n : Nat) (c : Cursor) :
    take n c = .error .truncated ↔ c.limit < c.pos + n := by
  unfold take
  split <;> simp_all

theorem bytes_length (c : Cursor) : c.bytes.length = c.remaining := by
  simp [Cursor.bytes]

end Silmaril.Dwarf.Wire
end
