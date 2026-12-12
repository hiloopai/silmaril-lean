module

public import Silmaril.Machine.AArch64.Step.Defs

/-!
# AArch64 step: proofs about the last instruction address

The proof of `add_four_overflows_iff` for `Silmaril.Machine.AArch64.Step.Thms`: among the
aligned addresses, `lastInstrAddress` is the only one at which `PC + 4` passes the top of
the address space.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Step

open Silmaril.Machine.AArch64

/-- For a PC that is a multiple of 4, `PC + 4` reaches `2^64` exactly at
`lastInstrAddress`. -/
theorem add_four_overflows_iff {pc : BitVec 64} (aligned : pc.toNat % 4 = 0) :
    2 ^ 64 ≤ pc.toNat + 4 ↔ pc = lastInstrAddress := by
  constructor
  · intro overflows
    apply BitVec.eq_of_toNat_eq
    have := pc.isLt
    simp only [lastInstrAddress, BitVec.toNat_ofNat]
    omega
  · rintro rfl
    decide

end Silmaril.Proofs.Machine.AArch64.Step
