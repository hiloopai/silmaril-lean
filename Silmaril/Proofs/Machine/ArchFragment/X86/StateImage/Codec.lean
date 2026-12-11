module

public import Silmaril.Machine.ArchFragment.X86.StateImage.Codec
import Silmaril.Prelude.Bytes.Digits.Thms

public section

namespace Silmaril.Proofs.Machine.ArchFragment.X86.StateImage
open Silmaril.Machine.ArchFragment.X86.StateImage
open Silmaril.KBytes

private theorem base (n : Nat) : 2 ^ (8 * n) = 256 ^ n := by
  rw [Nat.pow_mul]

private theorem bound (bs : List UInt8) : leVal bs < 256 ^ bs.length := by
  have h := leVal_unpack bs.length (leVal bs)
  rw [unpack_leVal] at h
  rw [h]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem decode_encode {l : Layout} (x : Image l) : decode? l x.encode = some x := by
  cases x with
  | mk v =>
    simp [decode?, Image.encode, length_unpack, leVal_unpack, ← base,
      Nat.mod_eq_of_lt v.isLt]

theorem encode_decode (l : Layout) (bs : List UInt8) :
    (decode? l bs).map Image.encode = if bs.length = l.size then some bs else none := by
  by_cases h : bs.length = l.size
  · simp [decode?, Image.encode, ← h, base, Nat.mod_eq_of_lt (bound bs), unpack_leVal]
  · simp [decode?, h]

end Silmaril.Proofs.Machine.ArchFragment.X86.StateImage
