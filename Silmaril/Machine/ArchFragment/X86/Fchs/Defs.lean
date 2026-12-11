module

public import Silmaril.Numeric.Ieee754.Std.Encoding

/-! # Reading an x87 register through the standard double-extended encoding -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X86.Fchs

open Silmaril.Numeric.Ieee754

/-- Split the register image into sign, exponent and significand (including the explicit J bit). -/
def fields80 (v : BitVec 80) : Std.Fields :=
  Std.Fields.ofNat (Std.X87.encoding .hardware) v.toNat

/-- The standard hardware reading. NaN signs and payloads remain visible in `fields80`. -/
def decode80 (v : BitVec 80) : Std.Datum :=
  Std.X87.decode .hardware (fields80 v)

end Silmaril.Machine.ArchFragment.X86.Fchs
