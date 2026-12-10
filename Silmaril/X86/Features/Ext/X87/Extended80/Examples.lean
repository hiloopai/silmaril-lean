module

import Silmaril.X86.Features.Ext.X87.Arith

/-! # The register codec reduces to the ISA's direct slices and concatenation -/

namespace Silmaril.X86.Features.Fpu

example (x : BitVec 80) : sign80 x = x.getLsbD 79 := rfl
example (x : BitVec 80) : exp80 x = (x.extractLsb' 64 15).toNat := rfl
example (x : BitVec 80) : sig80 x = (x.extractLsb' 0 64).toNat := rfl
example (s : Bool) (e m : Nat) :
    mk80 s e m = BitVec.ofBool s ++ BitVec.ofNat 15 e ++ BitVec.ofNat 64 m := rfl

example (s : Bool) : zero80 s = mk80 s 0 0 := rfl
example (s : Bool) : inf80 s = mk80 s 0x7FFF 0x8000000000000000 := rfl
example : indefinite = mk80 true 0x7FFF 0xC000000000000000 := rfl

end Silmaril.X86.Features.Fpu
