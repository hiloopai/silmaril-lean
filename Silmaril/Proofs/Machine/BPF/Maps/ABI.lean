module

public import Silmaril.Machine.BPF.Maps.ABI

public section
namespace Silmaril.Proofs.Machine.BPF.Maps
open Silmaril.Machine.BPF.Maps

@[local simp] theorem little_length (n x : Nat) : (little n x).length = n := by
  induction n generalizing x <;> simp_all [little]

theorem unsigned_little (n x : Nat) (h : x < 256 ^ n) : unsigned (little n x) = x := by
  induction n generalizing x with
  | zero => simp_all [little, unsigned]
  | succ n ih =>
    have bound : x / 256 < 256 ^ n := by rw [Nat.pow_succ] at h; omega
    rw [little, unsigned, ih _ bound]
    change x % 256 + 256 * (x / 256) = x
    omega

@[local simp] theorem len32 (x : UInt32) : (u32 x).length = 4 := little_length ..
@[local simp] theorem len64 (x : UInt64) : (u64 x).length = 8 := little_length ..

@[local simp] theorem unsigned32 (x : UInt32) : unsigned (u32 x) = x.toNat :=
  unsigned_little _ _ (UInt32.toNat_lt x)

@[local simp] theorem unsigned64 (x : UInt64) : unsigned (u64 x) = x.toNat :=
  unsigned_little _ _ (UInt64.toNat_lt x)

theorem legacy_roundtrip (d : Legacy) : Legacy.decode d.encode = some d := by
  simp [Legacy.decode, Legacy.encode, read32, List.drop_append,
    List.drop_eq_nil_of_le, List.take_of_length_le]

theorem attr_length (a : Attr) : a.encode.length = a.extent := by
  cases a <;> simp [Attr.encode, Attr.extent, Batch.encode, Create.encode, Legacy.encode,
    Elem.encode, fdKey]

theorem union_length (a : Attr) : a.unionBytes.length = 168 := by
  have h : a.extent ≤ 168 := by cases a <;> simp [Attr.extent]
  simp [Attr.unionBytes, attr_length, h]

set_option maxHeartbeats 2000000 in
theorem attr_padded_roundtrip (a : Attr) (n : Nat) (h : a.extent + n ≤ 168) :
    Attr.decode a.cmd (a.encode ++ List.replicate n 0) = some a := by
  cases a
  case batch op b =>
    cases op <;>
      simp [BatchOp.ctorIdx, Attr.decode, Attr.cmd, Attr.encode, Batch.encode,
        read32, read64, List.drop_append, List.drop_eq_nil_of_le] <;>
      simp [Attr.extent] at h <;> omega
  all_goals
    simp [Attr.decode, Attr.cmd, Attr.encode, Attr.extent, Create.encode, Legacy.encode,
      Elem.encode, fdKey, read32, read64, List.drop_append, List.drop_eq_nil_of_le]
    simp [Attr.extent] at h
    omega

theorem attr_roundtrip (a : Attr) : Attr.decode a.cmd a.encode = some a := by
  have h : a.extent + 0 ≤ 168 := by cases a <;> simp [Attr.extent]
  simpa using attr_padded_roundtrip a 0 h

end Silmaril.Proofs.Machine.BPF.Maps
