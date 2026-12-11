module

import Silmaril.X86.Features.Ext.X87.Arith

/-! # Kernel checks of the x87 codec and precision-controlled rounding -/

namespace Silmaril.X86.Features.Fpu

example (x : BitVec 80) : sign80 x = x.getLsbD 79 := rfl
example (x : BitVec 80) : exp80 x = (x.extractLsb' 64 15).toNat := rfl
example (x : BitVec 80) : sig80 x = (x.extractLsb' 0 64).toNat := rfl
example (s : Bool) (e m : Nat) :
    mk80 s e m = BitVec.ofBool s ++ BitVec.ofNat 15 e ++ BitVec.ofNat 64 m := rfl

example (s : Bool) : zero80 s = mk80 s 0 0 := rfl
example (s : Bool) : inf80 s = mk80 s 0x7FFF 0x8000000000000000 := rfl
example : indefinite = mk80 true 0x7FFF 0xC000000000000000 := rfl

/-- Run the same known-answer cases in the kernel and in the native benchmark. -/
public def Extended80.roundingChecks : Bool :=
  let check := fun (p : Nat) (rc : RC) (s : Bool) (m : Nat) (e : Int) (sticky : Bool)
      (expected : Extended80.Result) =>
    let r := Extended80.roundExt p rc s m e sticky { de := true }
    r == expected && Fpu.roundExt p rc s m e sticky { de := true } == expected.toPacked
  let pe : Exc := { de := true, pe := true }
  let ue : Exc := { pe with ue := true }
  let oe : Exc := { pe with oe := true }
  -- Halfway at PC 24, just above halfway at PC 53, exact at PC 64.
  check 24 .nearest false (2^24 + 1) (-24) false
    ⟨⟨0x3FFF, 0x8000000000000000⟩, pe, false, false⟩ &&
  check 53 .nearest true (2^54 + 2) (-54) true
    ⟨⟨0xBFFF, 0x8000000000000800⟩, pe, true, false⟩ &&
  check 64 .nearest false (2^63 + 1) (-63) false
    ⟨⟨0x3FFF, 0x8000000000000001⟩, { de := true }, false, false⟩ &&
  -- Negative zero and the first nonzero subnormal at PC 53.
  check 64 .nearest true 1 (-16446) false ⟨⟨0x8000, 0⟩, ue, false, true⟩ &&
  check 53 .down true 1 (-16446) false ⟨⟨0x8000, 0x800⟩, ue, true, true⟩ &&
  -- Directed overflow to infinity or maximum finite.
  check 64 .up false 1 16384 false ⟨⟨0x7FFF, 0x8000000000000000⟩, oe, true, false⟩ &&
  check 64 .zero true 1 16384 false ⟨⟨0xFFFE, 0xFFFFFFFFFFFFFFFF⟩, oe, false, false⟩

example : Extended80.roundingChecks = true := by decide +kernel

end Silmaril.X86.Features.Fpu
