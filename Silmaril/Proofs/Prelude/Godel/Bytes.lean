module

public import Silmaril.Prelude.Godel.Defs
import Init.Omega

namespace Silmaril.Proofs.Prelude.Godel

open Silmaril.Godel

public theorem natFromBytes_natToBytes (n : Nat) : natFromBytes? (natToBytes n) = some n := by
  have expBound : n.log2 + 1 ≤ 8 * (n.log2 / 8 + 1) := by omega
  have bound : n < 256 ^ (n.log2 / 8 + 1) := by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) expBound)
  have value : KBytes.leVal (natToBytes n) = n := by
    rw [natToBytes, KBytes.leVal_unpack, Nat.mod_eq_of_lt bound]
  simp [natFromBytes?, value]

public theorem natFromBytes_eq_some_iff (bytes : List UInt8) (n : Nat) :
    natFromBytes? bytes = some n ↔ natToBytes n = bytes := by
  constructor
  · intro h
    dsimp only [natFromBytes?] at h
    split at h <;> simp_all
  · rintro rfl
    exact natFromBytes_natToBytes n

end Silmaril.Proofs.Prelude.Godel
