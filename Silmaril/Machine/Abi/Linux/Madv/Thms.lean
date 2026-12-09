module

public import Silmaril.Machine.Abi.Linux.Madv.Defs

/-! # Proofs and executable checks for MADV selector codecs -/

@[expose] public section

namespace Silmaril.Machine.Abi.Linux.Madv

open Silmaril.Machine.Abi.Linux.Prot (CInt)

theorem linux_nonnegative (name : LinuxName) : 0 ≤ linuxInt name := by
  cases name <;> decide

theorem posix_nonnegative (name : PosixName) : 0 ≤ posixInt name := by
  cases name <;> decide

theorem linux_cInt_coherent (name : LinuxName) :
    name.cInt.signed = name.int ∧ name.cInt.unsigned = name.nat := by
  cases name <;>
    simp [LinuxName.cInt, LinuxName.int, LinuxName.nat, linuxInt, CInt.signed,
      CInt.unsigned]

theorem posix_cInt_coherent (name : PosixName) :
    name.cInt.signed = name.int ∧ name.cInt.unsigned = name.nat := by
  cases name <;>
    simp [PosixName.cInt, PosixName.int, PosixName.nat, posixInt, CInt.signed,
      CInt.unsigned]

theorem decodeLinux_roundtrip (name : LinuxName) :
    decodeLinux name.cInt = .ok name := by
  cases name <;>
    simp [decodeLinux, linuxOf, linuxNames, LinuxName.cInt, linuxInt, CInt.signed]

theorem decodePosix_roundtrip (name : PosixName) :
    decodePosix name.cInt = .ok name := by
  cases name <;>
    simp [decodePosix, posixOf, posixNames, PosixName.cInt, posixInt, CInt.signed]

theorem decodeLinux_rejection_preserves (raw original : CInt)
    (h : decodeLinux raw = .error (.unsupported original)) : original = raw := by
  unfold decodeLinux at h
  split at h
  · cases h
  · cases h
    rfl

theorem decodePosix_rejection_preserves (raw original : CInt)
    (h : decodePosix raw = .error (.unsupported original)) : original = raw := by
  unfold decodePosix at h
  split at h
  · cases h
  · cases h
    rfl

example : decodeLinux (CInt.mk (BitVec.ofInt 32 (-1))) =
    .error (.unsupported (CInt.mk (BitVec.ofInt 32 (-1)))) := by
  simp [decodeLinux, linuxOf, linuxNames, linuxInt, CInt.signed]
example : decodeLinux (CInt.mk (BitVec.ofInt 32 5)) =
    .error (.unsupported (CInt.mk (BitVec.ofInt 32 5))) := by
  simp [decodeLinux, linuxOf, linuxNames, linuxInt, CInt.signed]
example : decodeLinux (CInt.mk (BitVec.ofInt 32 (1 <<< 31))) =
    .error (.unsupported (CInt.mk (BitVec.ofInt 32 (1 <<< 31)))) := by
  simp [decodeLinux, linuxOf, linuxNames, linuxInt, CInt.signed]

example : decodePosix (CInt.mk (BitVec.ofInt 32 8)) =
    .error (.unsupported (CInt.mk (BitVec.ofInt 32 8))) := by
  simp [decodePosix, posixOf, posixNames, posixInt, CInt.signed]
example : decodePosix (CInt.mk (BitVec.ofInt 32 (1 <<< 31))) =
    .error (.unsupported (CInt.mk (BitVec.ofInt 32 (1 <<< 31)))) := by
  simp [decodePosix, posixOf, posixNames, posixInt, CInt.signed]

example : decodeLinux MADV_DONTNEED = .ok .dontneed := by
  exact decodeLinux_roundtrip .dontneed
example : decodePosix POSIX_MADV_DONTNEED = .ok .dontneed := by
  exact decodePosix_roundtrip .dontneed
example : linuxInt .dontneed = posixInt .dontneed := by decide
example : linuxInt .free ≠ posixInt .dontneed := by decide

example : LinuxName.int .normal = 0 := by decide
example : LinuxName.int .random = 1 := by decide
example : LinuxName.int .sequential = 2 := by decide
example : LinuxName.int .willneed = 3 := by decide
example : LinuxName.int .dontneed = 4 := by decide
example : PosixName.int .normal = 0 := by decide
example : PosixName.int .random = 1 := by decide
example : PosixName.int .sequential = 2 := by decide
example : PosixName.int .willneed = 3 := by decide
example : PosixName.int .dontneed = 4 := by decide

example : LinuxName.nat .dontneed = 4 := by decide
example : PosixName.nat .dontneed = 4 := by decide
example : LinuxName.nat .guardRemove = 103 := by decide

end Silmaril.Machine.Abi.Linux.Madv
