module

public import Silmaril.Logic.ACL2.Standard.BitSelection.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.Standard.Object

/-- A mask with the lowest naturally fixed number of bits set. -/
def logmask (width : Object) : Object := integer ((2 ^ width.natRank - 1 : Nat) : Int)

/-- Logical Bitops update, with ACL2 fixes for both payloads and both bounds. -/
def partInstallWidthLow (value packed width low : Object) : Object :=
  let width := width.nfix
  let low := low.nfix
  let mask := (logmask width).ash low
  let replacement := (loghead width value.ifix).ash low
  (packed.ifix.binaryLogand mask.lognot).binaryLogior replacement

/-- The common layout of a generated DEFbitstruct setter. -/
def fixedWidthUpdate (container width offset : Nat) (value packed : Object) : Object :=
  partInstallWidthLow (loghead (integer width) value) (loghead (integer container) packed)
    (integer width) (integer offset)

end Silmaril.Logic.ACL2.Standard.Object
