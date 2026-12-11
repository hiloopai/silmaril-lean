module

public import Silmaril.Machine.X86.Paging.Defs

public section

namespace Silmaril.Proofs.Machine.X86.Paging

open Silmaril.Machine.X86.Paging

theorem assemble_digit (w : BitVec 64) (n : Nat) :
    assemble (digit w) (offset4K w) n = w.toNat % span n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs : span (n + 1) = span n * 512 := by
      unfold span
      rw [show 12 + 9 * (n + 1) = (12 + 9 * n) + 9 by omega, Nat.pow_add]
    rw [assemble, ih, hs, Nat.mod_mul]
    simp only [digit, Nat.mul_comm, Nat.add_comm]

end Silmaril.Proofs.Machine.X86.Paging
