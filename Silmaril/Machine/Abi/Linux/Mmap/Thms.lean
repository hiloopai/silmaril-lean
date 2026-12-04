module

import Std.Tactic.BVDecide
public import Silmaril.Machine.Abi.Linux.Mmap.Defs

/-! # Proofs and fixtures for Linux mmap option words -/

@[expose] public section

namespace Silmaril.Machine.Abi.Linux.Mmap

open Silmaril.Machine.Abi.Linux.Prot (CInt)

theorem mapTypeOf_raw (raw : Raw) :
    mapTypeRaw (mapTypeOf raw) = raw &&& MAP_TYPE := by
  simp [mapTypeOf, mapTypeRaw, MapType.nat]

theorem mask_split (raw mask : Raw) :
    (raw &&& mask) ||| (raw &&& ~~~mask) = raw := by
  bv_decide

theorem hugeBits_decode (raw : Raw) :
    (decode raw).hugeBits = if hasHuge raw = true then raw &&& hugeFieldMask else 0 := by
  rfl

theorem decode_hugePage (raw : Raw) :
    (decode raw).hugePage =
      if hasHuge raw = true then some (BitVec.truncate 6 (raw >>> MAP_HUGE_SHIFT))
      else none := by
  have hmask : raw &&& qualifierMask &&& MAP_HUGETLB.raw = raw &&& MAP_HUGETLB.raw := by
    simp [qualifierMask, MAP_HUGETLB, Qualifier.raw, Qualifier.nat, qualifierCode]
    bv_decide
  by_cases hbit : raw &&& MAP_HUGETLB.raw = 0
  · have hzero : raw &&& qualifierMask &&& MAP_HUGETLB.raw = 0 := by
      rw [hmask, hbit]
    simp [Flags.hugePage, decode, hasHuge, hasBit, hzero]
    exact hbit
  · simp [Flags.hugePage, decode, hasHuge, hasBit, hmask,
      hugeFieldMask, MAP_HUGE_SHIFT]
    bv_decide

theorem mapType_views_coherent (value : MapType) :
    value.raw.toNat = value.nat ∧
      value.int = Int.ofNat value.nat ∧
      value.cInt.unsigned = value.nat := by
  have h := value.isLt
  simp [MapType.raw, MapType.nat, MapType.int, MapType.cInt,
    CInt.unsigned, BitVec.toNat_ofNat]
  omega

theorem qualifier_views_coherent (value : Qualifier) :
    value.raw.toNat = value.nat ∧
      value.int = Int.ofNat value.nat ∧
      value.cInt.unsigned = value.nat := by
  cases value <;>
    simp [Qualifier.raw, Qualifier.nat, Qualifier.int, Qualifier.cInt,
      qualifierCode, CInt.unsigned, BitVec.toNat_ofNat]

theorem hugeCode_views_coherent (value : HugeCode) :
    BitVec.truncate 6 (value.raw >>> MAP_HUGE_SHIFT) = value ∧
      BitVec.zeroExtend 64 value.cInt.raw = value.raw := by
  simp only [HugeCode.raw, HugeCode.cInt, MAP_HUGE_SHIFT]
  constructor <;> bv_decide

theorem decode_encode (raw : Raw) : encode (decode raw) = raw := by
  by_cases hh : hasHuge raw = true
  · simp [encode, decode, hasHuge, hasUninitialized, hasBit, qualifierMask, MAP_TYPE, hugeFieldMask,
      MAP_HUGETLB, MAP_FIXED,
      MAP_ANONYMOUS, MAP_GROWSDOWN, MAP_DENYWRITE, MAP_EXECUTABLE, MAP_LOCKED,
      MAP_NORESERVE, MAP_POPULATE, MAP_NONBLOCK, MAP_STACK, MAP_SYNC,
      MAP_FIXED_NOREPLACE, MAP_32BIT, MAP_ABOVE4G, MAP_UNINITIALIZED,
      Qualifier.raw, Qualifier.nat, qualifierCode, Qualifiers.raw,
      mapTypeRaw, mapTypeOf, MapType.nat, BitVec.toNat_and, BitVec.toNat_ofNat]
    bv_decide
  · by_cases hu : hasUninitialized raw = true
    · simp [encode, decode, hasHuge, hasUninitialized, hasBit, qualifierMask, MAP_TYPE,
        hugeFieldMask, MAP_HUGETLB, MAP_FIXED,
        MAP_ANONYMOUS, MAP_GROWSDOWN, MAP_DENYWRITE, MAP_EXECUTABLE, MAP_LOCKED,
        MAP_NORESERVE, MAP_POPULATE, MAP_NONBLOCK, MAP_STACK, MAP_SYNC,
        MAP_FIXED_NOREPLACE, MAP_32BIT, MAP_ABOVE4G, MAP_UNINITIALIZED,
        Qualifier.raw, Qualifier.nat, qualifierCode, Qualifiers.raw,
        mapTypeRaw, mapTypeOf, MapType.nat, BitVec.toNat_and, BitVec.toNat_ofNat]
      bv_decide
    · simp [encode, decode, hasHuge, hasUninitialized, hasBit, qualifierMask, MAP_TYPE,
        hugeFieldMask, MAP_HUGETLB, MAP_FIXED,
        MAP_ANONYMOUS, MAP_GROWSDOWN, MAP_DENYWRITE, MAP_EXECUTABLE, MAP_LOCKED,
        MAP_NORESERVE, MAP_POPULATE, MAP_NONBLOCK, MAP_STACK, MAP_SYNC,
        MAP_FIXED_NOREPLACE, MAP_32BIT, MAP_ABOVE4G, MAP_UNINITIALIZED,
        Qualifier.raw, Qualifier.nat, qualifierCode, Qualifiers.raw,
        mapTypeRaw, mapTypeOf, MapType.nat, BitVec.toNat_and, BitVec.toNat_ofNat]
      bv_decide

theorem decodeCInt_encodeCInt (value : CInt) :
    encodeCInt (decodeCInt value) = value := by
  cases value with
  | mk raw =>
    change CInt.mk (BitVec.truncate 32 (encode (decode (BitVec.zeroExtend 64 raw)))) =
      CInt.mk raw
    congr
    rw [decode_encode]
    bv_decide

theorem decode_residual_high_bits (raw : Raw) :
    (decode raw).residual &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ 32) =
      raw &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ 32) := by
  simp [decode, hasHuge, hasUninitialized, hasBit, MAP_TYPE, hugeFieldMask,
    MAP_HUGETLB, MAP_UNINITIALIZED, Qualifier.raw, Qualifier.nat, qualifierCode,
    qualifierMask, MAP_HUGE_SHIFT]
  bv_decide

theorem decode_contexts_disjoint (raw : Raw) :
    ((decode raw).hugePage.isSome && (decode raw).mapUninitialized) = false := by
  have hmask : raw &&& qualifierMask &&& MAP_HUGETLB.raw = raw &&& MAP_HUGETLB.raw := by
    simp [qualifierMask, MAP_HUGETLB, Qualifier.raw, Qualifier.nat, qualifierCode]
    bv_decide
  by_cases hbit : raw &&& MAP_HUGETLB.raw = 0
  · have hzero : raw &&& qualifierMask &&& MAP_HUGETLB.raw = 0 := by
      rw [hmask, hbit]
    simp [Flags.hugePage, decode, hasHuge, hasUninitialized, hasBit, hzero]
  · simp [Flags.hugePage, decode, hasHuge, hasUninitialized, hasBit, hmask]
    intro _ hz
    exact False.elim (hbit hz)

theorem decode_residual_disjoint (raw : Raw) :
    (decode raw).residual &&&
        (MAP_TYPE ||| qualifierMask |||
          if hasHuge raw = true then hugeFieldMask
          else if hasUninitialized raw = true then MAP_UNINITIALIZED.raw else 0) = 0 := by
  simp [decode, hasHuge, hasUninitialized, hasBit]
  bv_decide

example : MAP_SHARED.nat = 1 := by decide
example : MAP_PRIVATE.nat = 2 := by decide
example : MAP_SHARED_VALIDATE.nat = 3 := by decide
example : MAP_DROPPABLE.nat = 8 := by decide
example : MapType.nat (⟨0, by decide⟩ : MapType) = 0 := by decide
example : MapType.nat (⟨15, by decide⟩ : MapType) = 15 := by decide

example : mapTypeOf (BitVec.ofNat 64 3) = MAP_SHARED_VALIDATE := by decide
example : mapTypeOf (BitVec.ofNat 64 8) = MAP_DROPPABLE := by decide
example : mapTypeOf (BitVec.ofNat 64 0) = ⟨0, by decide⟩ := by decide
example : mapTypeOf (BitVec.ofNat 64 15) = ⟨15, by decide⟩ := by decide

example : MAP_FILE = BitVec.ofNat 64 0 := by rfl
example : MAP_ANON = MAP_ANONYMOUS := by rfl
example : MAP_32BIT.raw = BitVec.ofNat 64 0x40 := by rfl
example : MAP_ABOVE4G.raw = BitVec.ofNat 64 0x80 := by rfl
example : MAP_DENYWRITE.raw = BitVec.ofNat 64 0x800 := by rfl
example : MAP_NORESERVE.raw = BitVec.ofNat 64 0x4000 := by rfl
example : MAP_UNINITIALIZED.cInt.signed = 67108864 := by decide
example : MAP_UNINITIALIZED.cInt.unsigned = 67108864 := by decide
example : MAP_HUGE_16GB.cInt.signed = -2013265920 := by decide
example : MAP_HUGE_16GB.cInt.unsigned = 2281701376 := by decide
example : (CInt.mk (BitVec.ofNat 32 0x80000000)).signed = -2147483648 := by decide
example : (CInt.mk (BitVec.ofNat 32 0x80000000)).unsigned = 0x80000000 := by decide

example : (decode (MAP_HUGETLB.raw ||| BitVec.ofNat 64 (34 <<< 26))).hugePage =
    some MAP_HUGE_16GB := by decide
example : (decode (MAP_HUGETLB.raw ||| BitVec.ofNat 64 (1 <<< 26))).hugePage =
    some ⟨1, by decide⟩ := by decide
example : (decode MAP_HUGETLB.raw).hugePage = some ⟨0, by decide⟩ := by decide
example : (decode (MAP_HUGETLB.raw ||| BitVec.ofNat 64 (1 <<< 32))).residual =
    BitVec.ofNat 64 (1 <<< 32) := by decide
example : (decode MAP_UNINITIALIZED.raw).mapUninitialized = true := by decide
example : (decode (MAP_HUGETLB.raw ||| MAP_UNINITIALIZED.raw)).mapUninitialized = false := by decide
example : (decodeCInt (MAP_UNINITIALIZED.cInt)).mapUninitialized = true := by decide
example : (decodeCInt (CInt.mk (BitVec.ofNat 32 (MAP_HUGETLB.nat ||| (32 <<< 26))))).hugePage =
    some ⟨32, by decide⟩ := by decide
example : (decode (BitVec.ofNat 64 (1 <<< 63))).residual = BitVec.ofNat 64 (1 <<< 63) := by decide
example : (decode (BitVec.ofNat 64 (1 <<< 32))).residual = BitVec.ofNat 64 (1 <<< 32) := by decide
example : (decode (MAP_HUGETLB.raw ||| BitVec.ofNat 64 ((63 <<< 26) ||| (1 <<< 63)))).hugePage =
    some ⟨63, by decide⟩ := by decide

end Silmaril.Machine.Abi.Linux.Mmap
