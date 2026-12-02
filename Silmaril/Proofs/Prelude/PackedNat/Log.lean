module

public import Silmaril.Prelude.PackedNat.Log.Defs
public import Silmaril.Prelude.PackedNat.Thms
import Init.Omega

/-! Proofs for `Silmaril.Prelude.PackedNat.Log.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Prelude.PackedNat.Log

open Silmaril Silmaril.PackedLog

variable {h : Nat}

theorem val_join (a b : PackedLog h) : (join a b).val = a.val + 2 ^ (8 * 2 ^ h) * b.val :=
  PackedNat.val_join a b

theorem val_low (x : PackedLog (h + 1)) : (low x).val = x.val % 2 ^ (8 * 2 ^ h) :=
  PackedNat.val_low _ _ _

theorem val_high (x : PackedLog (h + 1)) : (high x).val = x.val / 2 ^ (8 * 2 ^ h) :=
  PackedNat.val_high _ _ _

theorem low_join (a b : PackedLog h) : low (join a b) = a :=
  PackedNat.ext (by rw [val_low, val_join, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt])

theorem high_join (a b : PackedLog h) : high (join a b) = b :=
  PackedNat.ext (by
    rw [val_high, val_join, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt a.isLt,
      Nat.zero_add])

theorem join_low_high (x : PackedLog (h + 1)) : join (low x) (high x) = x :=
  PackedNat.ext (by rw [val_join, val_low, val_high, Nat.mod_add_div])

theorem getByte_join (a b : PackedLog h) (i : Nat) :
    (join a b).getByte i = if i < 2 ^ h then a.getByte i else b.getByte (i - 2 ^ h) := by
  have e := PackedNat.getByte_join a b (by omega) i
  rw [show 8 * 2 ^ h / 8 = 2 ^ h by omega] at e
  exact e

theorem getByte_uniform (b : UInt8) : ∀ (h : Nat) {i : Nat}, i < 2 ^ h → (uniform h b).getByte i = b
  | 0, i, hi => by
    rw [show i = 0 by rw [Nat.pow_zero] at hi; omega, ← UInt8.toNat_inj, PackedNat.toNat_getByte]
    show b.toNat / 1 % 256 = _
    rw [Nat.div_one, Nat.mod_eq_of_lt b.toNat_lt]
  | h + 1, i, hi => by
    rw [uniform, getByte_join]
    rw [Nat.pow_succ] at hi
    split
    · exact getByte_uniform b h (by omega)
    · exact getByte_uniform b h (by omega)

theorem uniform_zero : ∀ h : Nat, uniform h 0 = 0
  | 0 => rfl
  | h + 1 => PackedNat.ext (by rw [uniform, val_join, uniform_zero h]; rfl)

theorem join_xor (a c b d : PackedLog h) : join a b ^^^ join c d = join (a ^^^ c) (b ^^^ d) :=
  PackedNat.ext (by
    show (PackedNat.join a b).val ^^^ (PackedNat.join c d).val
      = (PackedNat.join (a ^^^ c) (b ^^^ d)).val
    exact congrArg PackedNat.val (PackedNat.join_xor a c b d))

end Silmaril.Proofs.Prelude.PackedNat.Log
