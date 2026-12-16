module

public import Silmaril.Dwarf.Wire.Defs

public section
namespace Silmaril.Proofs.Dwarf.Wire
open Silmaril.Dwarf.Wire

theorem take_iff (n : Nat) (c s rest : Cursor) :
    take n c = .ok (s, rest) ↔ Partition c s rest n := by
  cases s
  cases rest
  unfold take Partition Advanced
  split <;> simp_all [eq_comm] <;> grind

private theorem digits (bs : List UInt8) :
    decode .little bs < 256 ^ bs.length ∧ lowBytes bs.length (decode .little bs) = bs := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    let r := decode .little bs
    have hb : b.toNat < 256 := b.toNat_lt
    change b.toNat + 256 * r < 256 ^ (bs.length + 1) ∧
      lowBytes (bs.length + 1) (b.toNat + 256 * r) = b :: bs
    have he : UInt8.ofNat (b.toNat + 256 * r) = b := by
      apply UInt8.toNat_inj.mp
      change (b.toNat + 256 * r) % 256 = b.toNat
      omega
    have hd : (b.toNat + 256 * r) / 256 = r := by omega
    rw [Nat.pow_succ, lowBytes, he, hd]
    exact ⟨by unfold r; omega, congrArg (b :: ·) ih.2⟩

theorem encode_decode (e : Endian) (bs : List UInt8) :
    decode e bs < 256 ^ bs.length ∧ encode e bs.length (decode e bs) = bs := by
  cases e
  · exact digits bs
  · obtain ⟨h, he⟩ := digits bs.reverse
    rw [List.length_reverse] at h he
    exact ⟨h, (congrArg List.reverse he).trans (List.reverse_reverse _)⟩

private theorem decode_low (n v : Nat) (hv : v < 256 ^ n) :
    decode .little (lowBytes n v) = v := by
  induction n generalizing v with
  | zero => simp [lowBytes, decode, Endian.order]; omega
  | succ n ih =>
    rw [Nat.pow_succ] at hv
    change (UInt8.ofNat v).toNat + 256 * decode .little (lowBytes n (v / 256)) = v
    rw [ih _ (by omega)]
    change v % 256 + 256 * (v / 256) = v
    omega

theorem decode_encode (e : Endian) (n v : Nat) (hv : v < 256 ^ n) :
    decode e (encode e n v) = v := by
  cases e <;> simpa [decode, encode, Endian.order] using decode_low n v hv

theorem uint_iff (e : Endian) (n : Nat) (c : Cursor) (v : Nat) (rest : Cursor) :
    uint e n c = .ok (v, rest) ↔ Field e n c v rest := by
  constructor
  · unfold uint
    split
    · simp
    · rename_i s r h
      intro he
      cases he
      have hp := (take_iff _ _ _ _).mp h
      have hn : s.bytes.length = n := by
        simp [Cursor.bytes, Cursor.remaining, hp.2.1, hp.2.2.1]
      obtain ⟨hv, hb⟩ := encode_decode e s.bytes
      rw [hn] at hv hb
      exact ⟨s, hp, hv, hb.symm⟩
  · rintro ⟨s, hp, hv, hb⟩
    simp only [uint, (take_iff _ _ _ _).mpr hp, hb, decode_encode e n v hv]

theorem resolve_iff (sections : Section → Option ByteArray) (off : Offset) (c : Cursor) :
    resolve sections off = .ok c ↔ sections off.sectionId = some c.data ∧
      c.pos = off.value ∧ c.limit = c.data.size ∧ c.pos < c.limit := by
  cases c
  unfold resolve
  split
  · simp_all
  · split <;> simp_all [eq_comm] <;> grind

end Silmaril.Proofs.Dwarf.Wire
end
