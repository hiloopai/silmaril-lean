module

public import Silmaril.Numeric.Ieee754.Defs

/-! # Tagged 48-bit words in binary64 storage -/

@[expose] public section

namespace Silmaril.Numeric.Ieee754.NaNBox48

/-- Sign 0, eleven exponent ones, quiet bit 1 and tag bits 001. -/
def tag : BitVec 16 := 0x7ff9#16

/-- Preserve all 48 bits of the uninterpreted word. -/
def encode (w : BitVec 48) : Binary64 := ⟨tag ++ w⟩

/-- The entire prefix is reserved, including the sign bit. -/
def recognizes (x : Binary64) : Bool := x.bits.extractLsb' 48 16 == tag

/-- Reject all other prefixes, including the arithmetic canonical NaN. -/
def decode (x : Binary64) : Option (BitVec 48) :=
  if recognizes x then some (x.bits.extractLsb' 0 48) else none

end Silmaril.Numeric.Ieee754.NaNBox48
