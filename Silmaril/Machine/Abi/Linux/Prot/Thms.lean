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

example : decodeCInt 0 = some PROT_NONE := by
  simp [decodeCInt, PROT_NONE, baseCode]
example : decodeCInt 1 = some PROT_READ := by
  simp [decodeCInt, PROT_READ, baseCode]
example : decodeCInt (-1) = none := by decide
example : decodeCInt 8 = none := by decide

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

end Silmaril.Machine.Abi.Linux.Prot
