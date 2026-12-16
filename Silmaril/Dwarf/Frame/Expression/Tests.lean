module

import Silmaril.Dwarf.Frame.Expression.Thms
meta import Silmaril.Dwarf.Frame.Expression.Defs

/-! # Static checks independent of expression evaluation -/

namespace Silmaril.Dwarf.Frame.Expression.Examples

def failure (bs : List UInt8) (depth : Nat := 0) : Option Fault :=
  match check .little .w64 depth bs with
  | .error why => some why
  | .ok () => none

-- Test all §6.4.2 restrictions after an instruction with a multibyte
-- operand. The very same byte may occur legally inside that operand.
#guard ([0x97, 0x98, 0x99, 0x9a, 0x9c, 0xa1, 0xa2, 0xa4, 0xa5, 0xa6, 0xa8, 0xa9] :
  List UInt8).all fun b =>
    failure [0x10, b, 1] == none ∧
    failure [0x10, b, 1, b] == some (.forbiddenOp 3 b.toNat)

#guard failure [0x08, 0x9c] == none
#guard failure [0x10, 0x9c] == some (.wire 1 .truncated)
#guard failure [0x23, 1] == some (.badStack 0)
#guard failure [0x23, 1] 1 == none
#guard failure [0x13] 1 == some (.badStack 1)
#guard failure [0x15, 1] 1 == some (.badStack 0)
#guard failure [0x94, 4] 1 == some (.unsupportedLoad 0 4)
#guard failure [0x94, 8] 1 == none
#guard failure [0x28, 1, 0] 1 == some (.unsupportedOp 0 0x28)
#guard failure [0xa3, 1, 0x9c] == some (.unsupportedOp 0 0xa3)
#guard failure [0xff] == some (.unsupportedOp 0 0xff)
#guard failure (List.replicate 1024 0x96) 1 == none
#guard failure (List.replicate 1025 0x96) 1 == some .tooLong
#guard failure [] 1 == some .empty

end Silmaril.Dwarf.Frame.Expression.Examples
