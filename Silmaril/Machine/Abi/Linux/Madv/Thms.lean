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

theorem decodeLinux_roundtrip (name : LinuxName) :
    decodeLinux name.cInt = .ok name := by
  cases name <;>
    simp [decodeLinux, linuxOf, linuxNames, LinuxName.cInt, linuxInt, CInt.signed]

theorem decodePosix_roundtrip (name : PosixName) :
    decodePosix name.cInt = .ok name := by
  cases name <;>
    simp [decodePosix, posixOf, posixNames, PosixName.cInt, posixInt, CInt.signed]

theorem decodeLinux_raw_recovery (raw : CInt) :
    match decodeLinux raw with
    | .ok _ => raw = raw
    | .error (.unsupported original) => original = raw := by
  unfold decodeLinux
  cases h : linuxOf raw.signed <;> simp

theorem decodePosix_raw_recovery (raw : CInt) :
    match decodePosix raw with
    | .ok _ => raw = raw
    | .error (.unsupported original) => original = raw := by
  unfold decodePosix
  cases h : posixOf raw.signed <;> simp

example : decodeLinux (CInt.mk (BitVec.ofInt 32 (-1))) =
    .error (.unsupported (CInt.mk (BitVec.ofInt 32 (-1)))) := by
  simp [decodeLinux, linuxOf, linuxNames, linuxInt, CInt.signed]
example : decodeLinux (CInt.mk (BitVec.ofInt 32 5)) =
    .error (.unsupported (CInt.mk (BitVec.ofInt 32 5))) := by
  simp [decodeLinux, linuxOf, linuxNames, linuxInt, CInt.signed]
example : decodeLinux (CInt.mk (BitVec.ofInt 32 (1 <<< 31))) =
    .error (.unsupported (CInt.mk (BitVec.ofInt 32 (1 <<< 31)))) := by
  simp [decodeLinux, linuxOf, linuxNames, linuxInt, CInt.signed]

example : decodeLinux MADV_DONTNEED = .ok .dontneed := by
  exact decodeLinux_roundtrip .dontneed
example : decodePosix POSIX_MADV_DONTNEED = .ok .dontneed := by
  exact decodePosix_roundtrip .dontneed
example : linuxInt .dontneed = posixInt .dontneed := by decide
example : linuxInt .free ≠ posixInt .dontneed := by decide

example : LinuxName.nat .dontneed = 4 := by decide
example : PosixName.nat .dontneed = 4 := by decide
example : LinuxName.nat .guardRemove = 103 := by decide

end Silmaril.Machine.Abi.Linux.Madv
