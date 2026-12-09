module

import Silmaril.Prelude.Sector.Page.Thms

/-! # BLAKE3 pages: kernel-checked examples -/

set_option exponentiation.threshold 8192

namespace Silmaril.Blake3Page

/-- A page whose byte `i` is `i % 256`. -/
private def ramp : Blake3Page :=
  ofNatWrap (KBytes.leVal ((List.range 1024).map UInt8.ofNat))

-- Byte 512 of the page is byte 0 of `second`; the number puts `second` above `first`.
example : getByte (ofNatWrap (2 ^ 4096)) 512 = 1 ∧ getByte (ofNatWrap (2 ^ 4096)) 511 = 0 ∧
    (ofNatWrap (2 ^ 4096)).second = Sector.ofNatWrap 1 ∧
    (ofNatWrap (2 ^ 4096)).first = Sector.zero := by
  decide +kernel

-- Checked and wrapping constructors at the boundary.
example : ofNat? (2 ^ 8192) = none ∧ ofNat? (2 ^ 8192 - 1) = some (ofNatWrap (2 ^ 8192 - 1)) ∧
    ofNatWrap (2 ^ 8192 + 3) = ofNatWrap 3 := by
  decide +kernel

-- Round trips and byte access on a full page.
example : ofBytes (toBytes ramp) = ramp ∧ ofList? (toListLE ramp) = some ramp ∧
    ofList? (List.replicate 1023 0) = none ∧ getByte ramp 1000 = 232 ∧
    getByte (setByte ramp 700 0xAB) 700 = 0xAB := by
  decide +kernel

-- Order: `second` decides first, then `first`.
example : ofNatWrap 5 < ofNatWrap (2 ^ 4096) ∧
    toListBE (ofNatWrap 5) < toListBE (ofNatWrap (2 ^ 4096)) ∧
    compare ramp zero = .gt := by
  decide +kernel

end Silmaril.Blake3Page
