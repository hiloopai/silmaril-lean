module

import Silmaril.Prelude.Sector.Thms

/-! # Sectors: kernel-checked examples

Every example is checked by the kernel (`decide +kernel`), on full 512-byte sectors. -/

set_option exponentiation.threshold 8192

namespace Silmaril.Sector

/-- A sector whose bytes are `0, 1, …, 255, 0, 1, …, 255` (byte `i` is `i % 256`). -/
private def ramp : Sector :=
  ofNatWrap (KBytes.leVal ((List.range 512).map UInt8.ofNat))

-- Checked and wrapping constructors at the boundary.
example : ofNat? (2 ^ 4096 - 1) = some (ofNatWrap (2 ^ 4096 - 1)) ∧ ofNat? (2 ^ 4096) = none ∧
    ofNatWrap (2 ^ 4096) = zero ∧ ofNatWrap (2 ^ 4096 + 7) = ofNatWrap 7 := by
  decide +kernel

-- Byte order: byte 0 is least significant; big-endian lists it last.
example : getByte (ofNatWrap 0x0102) 0 = 0x02 ∧ getByte (ofNatWrap 0x0102) 1 = 0x01 ∧
    getByte (ofNatWrap 0x0102) 2 = 0 ∧
    (toBytesBE (ofNatWrap 0x0102))[511] = 0x02 ∧ (toBytesBE (ofNatWrap 0x0102))[510] = 0x01 := by
  decide +kernel

example : getByte (ofNatWrap (2 ^ 4096 - 1)) 511 = 0xFF ∧ getByte ramp 300 = 44 ∧
    (toBytesLE ramp)[255] = 255 ∧ (toBytesBE ramp)[0] = 255 := by
  decide +kernel

-- Round trips on a full sector, by evaluation.
example : ofBytesLE (toBytesLE ramp) = ramp ∧ ofBytesBE (toBytesBE ramp) = ramp ∧
    ofListLE? (toListLE ramp) = some ramp := by
  decide +kernel

-- The checked list constructor rejects wrong lengths.
example : ofListLE? (List.replicate 511 0) = none ∧ ofListLE? (List.replicate 513 0) = none ∧
    ofListLE? (List.replicate 512 0) = some zero := by
  decide +kernel

-- Byte update agrees with `List.set` and leaves the other bytes alone.
example : getByte (setByte ramp 511 0xAB) 511 = 0xAB ∧ getByte (setByte ramp 511 0xAB) 0 = 0 ∧
    toListLE (setByte ramp 7 0) = (toListLE ramp).set 7 0 := by
  decide +kernel

-- Order: numeric, which is `memcmp` order of the big-endian bytes.
example : ofNatWrap 1 < ofNatWrap 256 ∧ toListBE (ofNatWrap 1) < toListBE (ofNatWrap 256) ∧
    compare ramp zero = .gt := by
  decide +kernel

end Silmaril.Sector
