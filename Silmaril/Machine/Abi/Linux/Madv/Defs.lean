module

public import Silmaril.Machine.Abi.Linux.Prot.Defs

/-!
# Linux and POSIX memory-advice selector codecs

This is an opt-in selector codec for the native x86-64 Linux v6.16 `madvise`
advice argument and the glibc 2.40 `posix_madvise` C API. The two selector
domains remain distinct even where their numeric values overlap. Both use the
existing signed 32-bit `Silmaril.Machine.Abi.Linux.Prot.CInt` value.

POSIX.1-2024 names `POSIX_MADV_NORMAL`, `POSIX_MADV_SEQUENTIAL`,
`POSIX_MADV_RANDOM`, `POSIX_MADV_WILLNEED`, and `POSIX_MADV_DONTNEED` and
describes advisory-only behavior. POSIX assigns no portable numeric values.
The pinned glibc header supplies the implementation's C numerals. Linux
v6.16's generic UAPI header supplies a sparse `MADV_*` table. Header presence
does not assert kernel configuration acceptance, privilege, or runtime effect.

Linux `madvise` has full-width native `unsigned long` address and `size_t`
length arguments and a signed C `int` advice. Its raw syscall returns a
machine-word zero or negative errno. glibc's `madvise` C wrapper returns `int`
with `-1` and `errno` on failure. `posix_madvise` returns zero or an error
number directly. glibc 2.40 returns zero for `POSIX_MADV_DONTNEED` without
calling Linux `madvise`, since Linux `MADV_DONTNEED` can discard changes while
POSIX advice cannot change access semantics.

Sources checked:

* POSIX Issue 8:
  <https://pubs.opengroup.org/onlinepubs/9799919799/functions/posix_madvise.html>,
  <https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/sys_mman.h.html>
* Linux v6.16:
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/include/uapi/asm-generic/mman-common.h>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/arch/x86/include/uapi/asm/mman.h>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/arch/x86/entry/syscalls/syscall_64.tbl>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/mm/madvise.c>
* glibc 2.40:
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/misc/sys/mman.h>,
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/sysdeps/unix/sysv/linux/bits/mman-linux.h>,
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/sysdeps/unix/sysv/linux/posix_madvise.c>,
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/sysdeps/unix/sysv/linux/x86_64/sysdep.h>

This module makes no acceptance, privilege, mapping, page, errno, wrapper
equivalence, or runtime-effect claim.
-/

@[expose] public section

namespace Silmaril.Machine.Abi.Linux.Madv

open Silmaril.Machine.Abi.Linux.Prot (CInt)

/-! ## Linux UAPI `MADV_*` -/

/-- Linux generic UAPI advice identifiers, including sparse values. -/
inductive LinuxName where
  | normal | random | sequential | willneed | dontneed
  | free | remove | dontfork | dofork | mergeable | unmergeable
  | hugepage | nohugepage | dontdump | dodump | wipeonfork | keeponfork
  | cold | pageout | populateRead | populateWrite | dontneedLocked
  | collapse | hwpoison | softOffline | guardInstall | guardRemove
  deriving DecidableEq, Repr

/-- The one numeric source for Linux `MADV_*` values. -/
def linuxInt : LinuxName → Int
  | .normal => 0
  | .random => 1
  | .sequential => 2
  | .willneed => 3
  | .dontneed => 4
  | .free => 8
  | .remove => 9
  | .dontfork => 10
  | .dofork => 11
  | .mergeable => 12
  | .unmergeable => 13
  | .hugepage => 14
  | .nohugepage => 15
  | .dontdump => 16
  | .dodump => 17
  | .wipeonfork => 18
  | .keeponfork => 19
  | .cold => 20
  | .pageout => 21
  | .populateRead => 22
  | .populateWrite => 23
  | .dontneedLocked => 24
  | .collapse => 25
  | .hwpoison => 100
  | .softOffline => 101
  | .guardInstall => 102
  | .guardRemove => 103

/-- Every Linux table value is nonnegative, so its Nat view is lawful. -/
def LinuxName.nat (name : LinuxName) : Nat := (linuxInt name).toNat

/-- The signed mathematical view of a Linux advice value. -/
def LinuxName.int (name : LinuxName) : Int := linuxInt name

/-- The signed C `int` view of a Linux advice value. -/
def LinuxName.cInt (name : LinuxName) : CInt :=
  ⟨BitVec.ofInt 32 (linuxInt name)⟩

def linuxNames : List LinuxName :=
  [.normal, .random, .sequential, .willneed, .dontneed, .free, .remove,
   .dontfork, .dofork, .mergeable, .unmergeable, .hugepage, .nohugepage,
   .dontdump, .dodump, .wipeonfork, .keeponfork, .cold, .pageout,
   .populateRead, .populateWrite, .dontneedLocked, .collapse, .hwpoison,
   .softOffline, .guardInstall, .guardRemove]

/-- A Linux advice constant rejected by this numeric selector codec. -/
inductive LinuxDecodeError where
  | unsupported (raw : CInt)
  deriving DecidableEq, Repr

def linuxOf (code : Int) : Option LinuxName :=
  linuxNames.find? fun name => linuxInt name = code

/-- Decode a Linux UAPI selector, preserving an unknown raw C word. -/
def decodeLinux (raw : CInt) : Except LinuxDecodeError LinuxName :=
  match linuxOf raw.signed with
  | some name => .ok name
  | none => .error (.unsupported raw)

/-! ## POSIX `POSIX_MADV_*` -/

/-- POSIX Issue 8 advice identifiers. Their numeric values are glibc-profile
values, not portable POSIX numerals. -/
inductive PosixName where
  | normal | sequential | random | willneed | dontneed
  deriving DecidableEq, Repr

/-- The one numeric source for glibc 2.40 POSIX advice values. -/
def posixInt : PosixName → Int
  | .normal => 0
  | .random => 1
  | .sequential => 2
  | .willneed => 3
  | .dontneed => 4

def PosixName.nat (name : PosixName) : Nat := (posixInt name).toNat
def PosixName.int (name : PosixName) : Int := posixInt name
def PosixName.cInt (name : PosixName) : CInt :=
  ⟨BitVec.ofInt 32 (posixInt name)⟩

def posixNames : List PosixName := [.normal, .sequential, .random, .willneed, .dontneed]

inductive PosixDecodeError where
  | unsupported (raw : CInt)
  deriving DecidableEq, Repr

def posixOf (code : Int) : Option PosixName :=
  posixNames.find? fun name => posixInt name = code

/-- Decode the glibc-profile POSIX selector, preserving unknown raw bits. -/
def decodePosix (raw : CInt) : Except PosixDecodeError PosixName :=
  match posixOf raw.signed with
  | some name => .ok name
  | none => .error (.unsupported raw)

/-! ## Explicit named C constants -/

def MADV_NORMAL : CInt := LinuxName.cInt .normal
def MADV_RANDOM : CInt := LinuxName.cInt .random
def MADV_SEQUENTIAL : CInt := LinuxName.cInt .sequential
def MADV_WILLNEED : CInt := LinuxName.cInt .willneed
def MADV_DONTNEED : CInt := LinuxName.cInt .dontneed
def MADV_FREE : CInt := LinuxName.cInt .free
def MADV_REMOVE : CInt := LinuxName.cInt .remove
def MADV_DONTFORK : CInt := LinuxName.cInt .dontfork
def MADV_DOFORK : CInt := LinuxName.cInt .dofork
def MADV_MERGEABLE : CInt := LinuxName.cInt .mergeable
def MADV_UNMERGEABLE : CInt := LinuxName.cInt .unmergeable
def MADV_HUGEPAGE : CInt := LinuxName.cInt .hugepage
def MADV_NOHUGEPAGE : CInt := LinuxName.cInt .nohugepage
def MADV_DONTDUMP : CInt := LinuxName.cInt .dontdump
def MADV_DODUMP : CInt := LinuxName.cInt .dodump
def MADV_WIPEONFORK : CInt := LinuxName.cInt .wipeonfork
def MADV_KEEPONFORK : CInt := LinuxName.cInt .keeponfork
def MADV_COLD : CInt := LinuxName.cInt .cold
def MADV_PAGEOUT : CInt := LinuxName.cInt .pageout
def MADV_POPULATE_READ : CInt := LinuxName.cInt .populateRead
def MADV_POPULATE_WRITE : CInt := LinuxName.cInt .populateWrite
def MADV_DONTNEED_LOCKED : CInt := LinuxName.cInt .dontneedLocked
def MADV_COLLAPSE : CInt := LinuxName.cInt .collapse
def MADV_HWPOISON : CInt := LinuxName.cInt .hwpoison
def MADV_SOFT_OFFLINE : CInt := LinuxName.cInt .softOffline
def MADV_GUARD_INSTALL : CInt := LinuxName.cInt .guardInstall
def MADV_GUARD_REMOVE : CInt := LinuxName.cInt .guardRemove

def POSIX_MADV_NORMAL : CInt := PosixName.cInt .normal
def POSIX_MADV_SEQUENTIAL : CInt := PosixName.cInt .sequential
def POSIX_MADV_RANDOM : CInt := PosixName.cInt .random
def POSIX_MADV_WILLNEED : CInt := PosixName.cInt .willneed
def POSIX_MADV_DONTNEED : CInt := PosixName.cInt .dontneed

end Silmaril.Machine.Abi.Linux.Madv
