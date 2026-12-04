module

public import Silmaril.Machine.Abi.Linux.Prot.Defs

/-! # Proofs and executable checks for the Linux protection-word codec -/

@[expose] public section

namespace Silmaril.Machine.Abi.Linux.Prot

theorem decode_encode (value : Base) : decode (encode value) = .ok value := by
  unfold decode encode
  simp only [BitVec.toNat_ofNat]
  have h : value.val % 2 ^ 64 = value.val := Nat.mod_eq_of_lt (by omega)
  split
  · next hlt =>
      congr 1
      apply Fin.ext
      exact Nat.mod_eq_of_lt (by omega)
  · next hlt => omega

theorem decode_unsignedLong_encode (value : Base) :
    decodeUnsignedLong (encode value) = .ok value :=
  decode_encode value

theorem decodeCInt_encodeCInt (value : Base) :
    decodeCInt (encodeCInt value) = .ok value := by
  cases value with
  | mk value hvalue =>
    unfold decodeCInt encodeCInt CInt.unsigned
    simp only [BitVec.toNat_ofNat]
    have hmod : value % 2 ^ 32 = value := Nat.mod_eq_of_lt (by omega)
    split
    · next hh =>
        congr 1
        apply Fin.ext
        exact hmod
    · next hh => omega

theorem base_views_coherent (name : BaseName) :
    name.raw.toNat = name.nat ∧
      name.int = Int.ofNat name.nat ∧
      name.cInt.unsigned = name.nat := by
  cases name <;>
    simp [BaseName.raw, BaseName.nat, BaseName.int, BaseName.cInt,
      BaseName.base, baseCode, CInt.unsigned, BitVec.toNat_ofNat]

theorem extension_views_coherent (value : Extension) :
    value.raw.toNat = value.nat ∧
      value.int = Int.ofNat value.nat ∧
      value.cInt.unsigned = value.nat := by
  cases value <;>
    simp [Extension.raw, Extension.nat, Extension.int, Extension.cInt,
      extensionRaw, CInt.unsigned, BitVec.toNat_ofNat]

example : decode (BitVec.ofNat 64 0) = .ok PROT_NONE := by
  simp [decode, PROT_NONE, baseCode, BitVec.toNat_ofNat]
example : decode (BitVec.ofNat 64 1) = .ok PROT_READ := by
  simp [decode, PROT_READ, baseCode, BitVec.toNat_ofNat]
example : decode (BitVec.ofNat 64 2) = .ok PROT_WRITE := by
  simp [decode, PROT_WRITE, baseCode, BitVec.toNat_ofNat]
example : decode (BitVec.ofNat 64 3) = .ok ⟨3, by decide⟩ := by
  simp [decode, BitVec.toNat_ofNat]
example : decode (BitVec.ofNat 64 4) = .ok PROT_EXEC := by
  simp [decode, PROT_EXEC, baseCode, BitVec.toNat_ofNat]
example : decode (BitVec.ofNat 64 5) = .ok ⟨5, by decide⟩ := by
  simp [decode, BitVec.toNat_ofNat]
example : decode (BitVec.ofNat 64 6) = .ok ⟨6, by decide⟩ := by
  simp [decode, BitVec.toNat_ofNat]
example : decode (BitVec.ofNat 64 7) = .ok ⟨7, by decide⟩ := by
  simp [decode, BitVec.toNat_ofNat]

example : decodeCInt (encodeCInt PROT_NONE) = .ok PROT_NONE := by
  exact decodeCInt_encodeCInt PROT_NONE
example : decodeCInt (encodeCInt PROT_READ) = .ok PROT_READ := by
  exact decodeCInt_encodeCInt PROT_READ

example : (CInt.mk (BitVec.ofNat 32 0x80000001)).signed = -2147483647 := by
  simp [CInt.signed]
example : (CInt.mk (BitVec.ofNat 32 0x80000001)).unsigned = 0x80000001 := by
  simp [CInt.unsigned, BitVec.toNat_ofNat]
example : (CInt.mk (BitVec.ofNat 32 0xffffffff)).signed = -1 := by
  simp [CInt.signed]
example : (CInt.mk (BitVec.ofNat 32 0xffffffff)).unsigned = 0xffffffff := by
  simp [CInt.unsigned, BitVec.toNat_ofNat]
example : decodeCInt (CInt.mk (BitVec.ofNat 32 0xffffffff)) =
    .error (.unsupported (BitVec.ofNat 32 0xffffffff)) := by
  simp [decodeCInt, CInt.unsigned, BitVec.toNat_ofNat]

example : Silmaril.Machine.Abi.Linux.Prot.CInt.signed
    (Silmaril.Machine.Abi.Linux.Prot.CInt.mk (BitVec.ofNat 32 1)) = 1 := by
  rfl
example : Silmaril.Machine.Abi.Linux.Prot.CInt.raw
    (Silmaril.Machine.Abi.Linux.Prot.CInt.mk (BitVec.ofNat 32 1)) = BitVec.ofNat 32 1 := by
  rfl

example : decode (BitVec.ofNat 64 (1 <<< 32 ||| 1)) =
    .error (.unsupported (BitVec.ofNat 64 (1 <<< 32 ||| 1))) := by
  simp [decode, BitVec.toNat_ofNat]

example : decode (BitVec.ofNat 64 (1 <<< 63)) =
    .error (.unsupported (BitVec.ofNat 64 (1 <<< 63))) := by
  simp [decode, BitVec.toNat_ofNat]

example : decode (extensionRaw .sem) =
    .error (.unsupported (extensionRaw .sem)) := by
  simp [decode, extensionRaw, BitVec.toNat_ofNat]

example : decodeExtension (extensionRaw .growsDown) =
    some (.growsDown, extensionRaw .growsDown) := by
  simp [decodeExtension, extensionRaw]

example : decodeExtension (BitVec.ofNat 64 (0x01000000 ||| 1)) = none := by
  simp [decodeExtension, extensionRaw]

example : decode (BitVec.ofNat 64 (0x01000000 ||| 1)) =
    .error (.unsupported (BitVec.ofNat 64 (0x01000000 ||| 1))) := by
  simp [decode, BitVec.toNat_ofNat]

end Silmaril.Machine.Abi.Linux.Prot
