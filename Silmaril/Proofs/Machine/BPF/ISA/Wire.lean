module

public import Silmaril.Machine.BPF.ISA.Wire

public section
namespace Silmaril.Proofs.Machine.BPF.ISA
open Silmaril.Machine.BPF.ISA Wire

theorem join_split {n : Nat} (e : Endian) (x : BitVec (n + n)) : join e (split e n x) = x := by
  cases e <;> exact BitVec.extractLsb'_append_extractLsb'

theorem split_join {n : Nat} (e : Endian) (p : BitVec n × BitVec n) : split e n (join e p) = p := by
  cases e <;> simp only [split, join, BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right, Prod.eta]

theorem get_put (e : Endian) (x : Imm) : get32 e (put32 e x) = x := by
  simp only [get32, put32, join_split, Prod.eta]

theorem put_get (e : Endian) (p : Bytes4) : put32 e (get32 e p) = p := by
  simp only [get32, put32, split_join, Prod.eta]

theorem classic_unpack_pack (e : Endian) (r : Classic.Raw) :
    Classic.Raw.unpack e (r.pack e) = r := by
  simp only [Classic.Raw.unpack, Classic.Raw.pack, join_split, get_put]

theorem classic_pack_unpack (e : Endian) (s : Slot) :
    (Classic.Raw.unpack e s).pack e = s := by
  simp only [Classic.Raw.unpack, Classic.Raw.pack, split_join, put_get, Prod.eta]

theorem extended_unpack_pack (e : Endian) (r : Extended.Raw) :
    Extended.Raw.unpack e (r.pack e) = r := by
  simp only [Extended.Raw.unpack, Extended.Raw.pack, join_split, split_join, get_put]

theorem extended_pack_unpack (e : Endian) (s : Slot) :
    (Extended.Raw.unpack e s).pack e = s := by
  simp only [Extended.Raw.unpack, Extended.Raw.pack, join_split, split_join, put_get, Prod.eta]

theorem read_write (xs : List Slot) : read (write xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons s ss ih =>
    rcases s with ⟨⟨a, b⟩, ⟨c, d⟩, ⟨f, g⟩, h, i⟩
    change (read (write ss)).map _ = _
    rw [ih]
    rfl

theorem write_read {ss : List Slot} (xs : List Byte) (h : read xs = some ss) : write ss = xs := by
  fun_induction read xs generalizing ss with
  | case1 => cases h; rfl
  | case2 a b c d f g i j rest ih =>
    cases he : read rest with
    | none => simp [he] at h
    | some tail =>
      simp [he] at h
      subst ss
      change _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: write tail = _
      rw [ih he]
  | case3 => cases h

end Silmaril.Proofs.Machine.BPF.ISA
