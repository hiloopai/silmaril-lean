module

public import Silmaril.Prelude.PackedBytes.Defs
public import Silmaril.Prelude.PackedNat.Bytes.Thms
public import Silmaril.Prelude.PackedNat.Words.Thms
import Init.Omega

/-! Proofs for `Silmaril.Prelude.PackedBytes.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Prelude.PackedBytes.Basic

open Silmaril Silmaril.PackedBytes

theorem toList_ofListExact?_of_length {n : Nat} {bs : List UInt8} {x : PackedBytes n}
    (h : ofListExact? bs = some x) : x.toList = bs := by
  have hx : bs.length = n := by
    unfold PackedBytes.ofListExact? at h
    split at h
    · assumption
    · simp_all
  have hopt : PackedNat.ofListLE? bs = some x.toPacked := by
    unfold PackedBytes.ofListExact? at h
    simp [hx] at h
    rcases Option.map_eq_some_iff.mp h with ⟨p, hp, hpx⟩
    cases hpx
    exact hp
  have hv := (PackedNat.ofListLE?_eq_some_iff _ _).1 hopt |>.2
  have hn : (8 * n) % 8 = 0 := by omega
  have hlist := PackedNat.toListLE_of_ofListLE?_of_length
    ((PackedNat.ofListLE?_eq_some_iff _ _).2 ⟨by omega, hv⟩) (by omega)
  exact hlist

theorem ofListExact?_toList {n : Nat} (x : PackedBytes n) :
    ofListExact? x.toList = some x := by
  have hn : (8 * n) % 8 = 0 := by omega
  unfold ofListExact?
  have hlen : x.toPacked.toListLE.length = n := by
    rw [PackedNat.length_toListLE]
    omega
  have hlen' : x.toList.length = n := by
    change x.toPacked.toListLE.length = n
    exact hlen
  simp only [hlen']
  change (PackedNat.ofListLE? x.toPacked.toListLE).map (fun p => ⟨p⟩) = some x
  rw [PackedNat.ofListLE?_toListLE hn]
  rfl

theorem get_slice {n : Nat} (x : PackedBytes n) (offset length : Nat)
    (h : offset + length ≤ n) (i : Fin length) :
    (x.slice offset length h).get i = x.toPacked.getByte (offset + i.val) := by
  change (x.toPacked.getSlice (8 * offset) (8 * length)).getByte i.val =
    x.toPacked.getByte (offset + i.val)
  rw [PackedNat.getByte_eq_toUInt8, PackedNat.getByte_eq_toUInt8]
  congr 1
  apply PackedNat.ext
  simp only [PackedNat.getSlice]
  rw [PackedNat.slice_slice (by omega)]
  simp [Nat.mul_add]

theorem rolling_eq_unpack : ∀ k v : Nat,
    decodeRolling k v = KBytes.unpack k v
  | 0, v => by simp [decodeRolling, KBytes.unpack]
  | k + 1, v => by
      simp only [decodeRolling, KBytes.unpack]
      rw [PackedNat.slice_eq]
      have hpow : (2 : Nat) ^ 8 = 256 := by decide +kernel
      congr 1
      · apply UInt8.toNat_inj.mp
        simp [UInt8.toNat_ofNat', hpow]
      · change decodeRolling k (Nat.shiftRight v 8) = KBytes.unpack k (v / 256)
        have hshift : Nat.shiftRight v 8 = v / 256 := by
          simpa [hpow] using (PackedNat.shiftRight_mul_eight v 1)
        rw [hshift]
        exact rolling_eq_unpack k (v / 256)

theorem chunked_eq_unpack (chunk chunks v : Nat) :
    decodeChunked chunk chunks v = KBytes.unpack (chunk * chunks) v := by
  induction chunks generalizing v with
  | zero => rfl
  | succ chunks ih =>
      rw [decodeChunked, rolling_eq_unpack, ih]
      rw [Nat.mul_succ, Nat.add_comm (chunk * chunks) chunk]
      rw [PackedNat.slice_eq]
      simp only [Nat.pow_zero, Nat.div_one]
      have hshift : Nat.shiftRight v (8 * chunk) = v / 256 ^ chunk := by
        simpa using (PackedNat.shiftRight_mul_eight v chunk)
      rw [hshift]
      have hpow : 2 ^ (8 * chunk) = 256 ^ chunk := by
        rw [Nat.pow_mul]
      rw [hpow]
      rw [Base256.unpack_mod_pow]
      exact (Base256.unpack_add chunk (chunk * chunks) v).symm

end Silmaril.Proofs.Prelude.PackedBytes.Basic
