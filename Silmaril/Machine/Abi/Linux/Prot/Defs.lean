module

public import Mathlib.Data.BitVec

/-!
# Linux x86-64 LP64 protection-word codec

This is an opt-in value codec for the base `PROT_*` values used by Linux
`mmap`, `mprotect`, and `pkey_mprotect`. It is pinned to the native x86-64
LP64 profile of Linux v6.16. The kernel declarations use full-width
`unsigned long` registers for the protection word, while the POSIX and glibc
C declarations use a signed `int` parameter. These entry points are kept
separate here. This module does not perform C-to-kernel argument marshalling
and does not state a memory-permission policy.

The base values are the Linux numeric values. POSIX.1-2024 requires the names
and their stated meanings but assigns no portable numeric values. POSIX also
allows an implementation to permit some accesses beyond the requested
protection, subject to its prohibition on writes without `PROT_WRITE` and all
access with `PROT_NONE`; a decoded word is therefore not an assertion about
hardware-effective permissions.

The signed C `int` view corresponds to `Scalar.int32` in
`Silmaril.Machine.Abi.CtypeBridge`, while the native `unsigned long` view
corresponds to its LP64 `Scalar.uint64` representation. The raw native word
is preserved in rejection and in the separate known-extension view.

Sources checked for this lane:

* POSIX Issue 8 `<sys/mman.h>` and `mmap`/`mprotect`:
  <https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/sys_mman.h.html>,
  <https://pubs.opengroup.org/onlinepubs/9799919799/functions/mmap.html>,
  <https://pubs.opengroup.org/onlinepubs/9799919799/functions/mprotect.html>
* Linux v6.16 UAPI values and syscall declarations:
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/include/uapi/asm-generic/mman-common.h>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/arch/x86/include/uapi/asm/mman.h>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/mm/mmap.c>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/mm/mprotect.c>
* glibc 2.40 declarations and x86-64 syscall lowering:
  <https://raw.githubusercontent.com/bminor/glibc/release/2.40/master/misc/sys/mman.h>,
  <https://raw.githubusercontent.com/bminor/glibc/release/2.40/master/sysdeps/unix/sysv/linux/mmap.c>,
  <https://raw.githubusercontent.com/bminor/glibc/release/2.40/master/sysdeps/unix/sysv/linux/x86_64/sysdep.h>

Downstream migration of legacy LPS constants and callers is intentionally
deferred.
-/

@[expose] public section

namespace Silmaril.Machine.Abi.Linux.Prot

/-! ## Base values -/

/-- A native protection word, represented at its full 64-bit register width. -/
abbrev Raw := BitVec 64

/-- The normalized base domain, bounded by the eight possible three-bit masks. -/
abbrev Base := Fin 8

/-- The one numeric source for the four named base constants. -/
inductive BaseName where
  | none
  | read
  | write
  | exec
  deriving DecidableEq, Repr

/-- Numeric Linux values for the base `PROT_*` names. -/
def baseCode : BaseName → Base
  | .none => ⟨0, by decide⟩
  | .read => ⟨1, by decide⟩
  | .write => ⟨2, by decide⟩
  | .exec => ⟨4, by decide⟩

/-- Linux `PROT_NONE`. -/
def PROT_NONE : Base := baseCode .none
/-- Linux `PROT_READ`. -/
def PROT_READ : Base := baseCode .read
/-- Linux `PROT_WRITE`. -/
def PROT_WRITE : Base := baseCode .write
/-- Linux `PROT_EXEC`. -/
def PROT_EXEC : Base := baseCode .exec

/-- Encode a normalized base value as a native 64-bit protection word. -/
def encode (value : Base) : Raw := BitVec.ofNat 64 value.val

/-! ## Rejection-preserving native decode -/

/-- A native word rejected by the base codec. -/
inductive DecodeError where
  | unsupported (raw : Raw)
  deriving DecidableEq, Repr

/-- Decode only the normalized base range, preserving the rejected word. -/
def decode (raw : Raw) : Except DecodeError Base :=
  if h : raw.toNat < 8 then .ok ⟨raw.toNat, h⟩ else .error (.unsupported raw)

/-- Decode the full-width `unsigned long` protection argument used by native
Linux `mmap`, `mprotect`, and `pkey_mprotect`. -/
def decodeUnsignedLong : Raw → Except DecodeError Base := decode

/-! ## Signed C `int` view -/

/-- Decode the signed mathematical value supplied to the C `int` parameter.
Only values in the normalized base range are accepted. -/
def decodeCInt (value : Int) : Option Base :=
  if h : 0 ≤ value ∧ value < 8 then some ⟨value.toNat, by omega⟩ else none

/-! ## Known extensions -/

/-- Linux protection-word extensions kept outside the normalized base codec. -/
inductive Extension where
  | sem
  | growsDown
  | growsUp
  deriving DecidableEq, Repr

/-- Numeric Linux values of recognized extension words. -/
def extensionRaw : Extension → Raw
  | .sem => BitVec.ofNat 64 0x8
  | .growsDown => BitVec.ofNat 64 0x01000000
  | .growsUp => BitVec.ofNat 64 0x02000000

/-- Recognize a known extension while retaining the exact input word. -/
def decodeExtension (raw : Raw) : Option (Extension × Raw) :=
  match raw with
  | _ =>
    if raw = extensionRaw .sem then some (.sem, raw)
    else if raw = extensionRaw .growsDown then some (.growsDown, raw)
    else if raw = extensionRaw .growsUp then some (.growsUp, raw)
    else none

end Silmaril.Machine.Abi.Linux.Prot
