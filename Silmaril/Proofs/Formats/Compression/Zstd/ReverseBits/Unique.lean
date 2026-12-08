module

public import Silmaril.Formats.Compression.Zstd.ReverseBits.Defs
import Init.Omega

public section

/-! The end marker of a reverse bitstream fixes its initial cursor. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.ReverseBits.Unique

open Silmaril.Formats.Compression.Zstd

theorem width_unique {x w v : Nat} (lo : 2 ^ w ≤ x) (hi : x < 2 ^ (w + 1)) (lo' : 2 ^ v ≤ x)
    (hi' : x < 2 ^ (v + 1)) : w = v := by
  rcases Nat.lt_trichotomy w v with h | h | h
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show w + 1 ≤ v by omega); omega
  · exact h
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show v + 1 ≤ w by omega); omega

/-- The end marker fixes the initial cursor of a reverse bitstream. -/
theorem startWire_unique {input : List UInt8} {cursor cursor' : ReverseBits.Cursor}
    (wire : ReverseBits.StartWire input cursor) (wire' : ReverseBits.StartWire input cursor') :
    cursor = cursor' := by
  obtain ⟨front, last, width, rfl, _, lo, hi, rfl⟩ := wire
  obtain ⟨front', last', width', same, _, lo', hi', rfl⟩ := wire'
  obtain ⟨rfl, lasts⟩ := List.append_inj' same rfl
  simp only [List.cons.injEq, and_true] at lasts
  subst lasts
  rw [width_unique lo hi lo' hi']

end Silmaril.Proofs.Formats.Compression.Zstd.ReverseBits.Unique
