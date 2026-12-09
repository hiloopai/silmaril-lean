module

public import Silmaril.Libc.AllocLoad.Defs
public import Silmaril.Libc.SysWrap.Defs

/-!
# The existing `mmap` failure value and wrapper errno convention

This small proof module connects the existing `AllocLoad.mapFailed` value to
the existing `SysWrap.Conv.errno64` failure word. It introduces no new
sentinel or result classifier. The profile is native x86-64 Linux LP64 with
glibc 2.40. POSIX.1-2024 specifies `MAP_FAILED` as a `void *` failure sentinel
and gives it no portable numeric representation.

glibc 2.40 defines `MAP_FAILED` as `((void *) -1)` and declares `mmap` to
return `void *`. Its `mmap64` wrapper can fail an offset precheck with
`EINVAL` before the syscall and returns `MAP_FAILED`. The raw Linux syscall
uses unsigned-long register words and returns negative kernel errors. The
existing `SysWrap.isErr` predicate recognizes the native interval
`[-4095, -1]`, while `SysWrap.errnoOf` is applied here only to explicitly
negative native error words. The numeric all-ones sentinel overlaps the
raw native `-1` error word, but equality with `MAP_FAILED` does not itself infer
an errno, pointer validity, or dereference safety. Null remains a distinct word.

Sources:

* POSIX.1-2024 `<sys/mman.h>`:
  <https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/sys_mman.h.html>
* POSIX.1-2024 `mmap`:
  <https://pubs.opengroup.org/onlinepubs/9799919799/functions/mmap.html>
* glibc 2.40 `<sys/mman.h>`:
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/misc/sys/mman.h>
* glibc 2.40 `mmap64` precheck:
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/sysdeps/unix/sysv/linux/mmap64.c>
* Linux v6.16 native x86-64 mmap declaration:
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/arch/x86/kernel/sys_x86_64.c>
-/

@[expose] public section

namespace Silmaril.Libc.AllocLoad

open Silmaril.X86 (Word)
open Silmaril.Libc.SysWrap

/-- The existing `AllocLoad.mapFailed` value at native 64-bit word width. -/
def mapFailedWord : Word := BitVec.ofNat 64 mapFailed

theorem mapFailedWord_eq_errno64_fail :
    mapFailedWord = Conv.failValue .errno64 := by
  decide

theorem mapFailedWord_is_native_error_bits :
    isErr mapFailedWord = true := by
  decide

theorem mapFailedWord_ne_null : mapFailedWord ≠ (0#64) := by
  decide

/-! The raw error predicate boundaries, including the first non-error word. -/

example : isErr (BitVec.ofInt 64 (-4096)) = false := by decide
example : isErr (BitVec.ofInt 64 (-4095)) = true := by decide
example : isErr (BitVec.ofInt 64 (-2)) = true := by decide
example : isErr (BitVec.ofInt 64 (-1)) = true := by decide
example : isErr (BitVec.ofInt 64 0) = false := by decide
example : isErr (BitVec.ofInt 64 1) = false := by decide

/-! Libc sentinel equality is checked independently from raw errno decoding. -/

example : (BitVec.ofInt 64 (-4096) = mapFailedWord) = false := by decide
example : (BitVec.ofInt 64 (-4095) = mapFailedWord) = false := by decide
example : (BitVec.ofInt 64 (-2) = mapFailedWord) = false := by decide
example : (BitVec.ofInt 64 (-1) = mapFailedWord) = true := by decide
example : (BitVec.ofInt 64 0 = mapFailedWord) = false := by decide

/-! `errnoOf` is checked on explicit native kernel error words. -/

example : errnoOf (BitVec.ofInt 64 (-4095)) = BitVec.ofNat 64 4095 := by decide
example : errnoOf (BitVec.ofInt 64 (-2)) = BitVec.ofNat 64 2 := by decide
example : errnoOf (BitVec.ofInt 64 (-1)) = BitVec.ofNat 64 1 := by decide

end Silmaril.Libc.AllocLoad
