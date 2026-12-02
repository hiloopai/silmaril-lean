module

public import Silmaril.Prelude.Bytes.Digits.Defs

/-! # Base-256 digits of a natural number

`digit v i` is byte `i` of `v` in base 256 (byte `0` least significant), and `setDigit v i b`
replaces it. These are the byte read and write of every little-endian bounded-number
representation: `Sector.getByte`/`Sector.setByte` are `digit`/`setDigit` on `val`, and the lanes
of `Silmaril.Machine.PageStorage` use them on 256-bit words. The laws, and the facts about
`KBytes.unpack`/`KBytes.leVal` they need, are in `Silmaril.Prelude.Sector.Digits.Thms`.
-/

@[expose] public section

namespace Silmaril.Base256

/-- Byte `i` of `v`: `v / 256 ^ i`, truncated to 8 bits. -/
def digit (v i : Nat) : UInt8 := UInt8.ofNat (v / 256 ^ i)

/-- `v` with byte `i` replaced by `b`: the bytes below `i`, then `b`, then the bytes above `i`. -/
def setDigit (v i : Nat) (b : UInt8) : Nat :=
  v % 256 ^ i + 256 ^ i * (b.toNat + 256 * (v / 256 ^ (i + 1)))

end Silmaril.Base256
