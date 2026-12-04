module

public import Mathlib.Data.BitVec

/-!
# Linux signed 32-bit C integer value

The native x86-64 Linux ABI supplies C `int` values as 32-bit bit patterns.
This small value leaf exposes both their signed mathematical interpretation and
their unsigned raw-bit interpretation. Constant-family codecs can reuse it
without importing a C signature or reflection layer.
-/

@[expose] public section

namespace Silmaril.Machine.Abi.Linux

/-- A signed C `int`, retaining its exact 32-bit representation. -/
structure CInt where
  raw : BitVec 32
  deriving DecidableEq, Repr

/-- The signed mathematical view of a C `int` bit pattern. -/
def CInt.signed (value : CInt) : Int := value.raw.toInt

/-- The unsigned bit-pattern view of a C `int`. -/
def CInt.unsigned (value : CInt) : Nat := value.raw.toNat

end Silmaril.Machine.Abi.Linux
