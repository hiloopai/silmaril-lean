module

public import Mathlib.Data.BitVec

/-!
# Linux x86-64 LP64 protection-word codec

This is an opt-in value codec for the base `PROT_*` values used by Linux
`mmap` and `mprotect`. It is pinned to the native x86-64 LP64 profile of
Linux v6.16. The kernel declarations use full-width `unsigned long` registers
for the protection word, while the POSIX and glibc C declarations for these
functions use a signed `int` parameter. `pkey_mprotect` is a Linux and glibc
extension and is not a POSIX function. These entry points are kept separate
here. This module does not perform C-to-kernel argument marshalling and does
not state a memory-permission policy.

The base values are the Linux numeric values. POSIX.1-2024 requires the names
and their stated meanings but assigns no portable numeric values. POSIX also
allows an implementation to permit some accesses beyond the requested
protection, subject to its prohibition on writes without `PROT_WRITE` and all
access with `PROT_NONE`; a decoded word is therefore not an assertion about
hardware-effective permissions.

The signed C `int` view corresponds to the `Scalar.int32` type tag in
`Silmaril.Machine.Abi.CtypeBridge`. The native `unsigned long` view
corresponds to its LP64 `Scalar.uint64` type tag, which selects the C type
`unsigned long`; those tags are type classifications, not value
representations. The raw native word is preserved in rejection and in the
separate known-extension view. C rejection preserves the exact 32-bit C raw
word as well. The existing C API value machinery uses `BitVec 32` for its
`int32` value, but its surrounding signature layer is not a small Linux value
dependency. This leaf keeps `CInt` as an independent reusable 32-bit Linux
ABI value type for future constant families.

Sources checked for this lane:

* POSIX Issue 8 `<sys/mman.h>` and `mmap`/`mprotect`:
  <https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/sys_mman.h.html>,
  <https://pubs.opengroup.org/onlinepubs/9799919799/functions/mmap.html>,
  <https://pubs.opengroup.org/onlinepubs/9799919799/functions/mprotect.html>
* Linux v6.16 UAPI values and syscall declarations:
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/include/uapi/asm-generic/mman-common.h>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/arch/x86/include/uapi/asm/mman.h>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/arch/x86/kernel/sys_x86_64.c>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/mm/mmap.c>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/mm/mprotect.c>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/arch/x86/mm/pkeys.c>
* glibc 2.40 declarations and x86-64 syscall lowering:
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/misc/sys/mman.h>,
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/sysdeps/unix/sysv/linux/mmap.c>,
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/sysdeps/unix/sysv/linux/x86_64/sysdep.h>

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

/-! ## Base named views -/

/-- The normalized base value named by a `BaseName`. -/
def BaseName.base (name : BaseName) : Base := baseCode name

/-- The unsigned natural-number view of a named base constant. -/
def BaseName.nat (name : BaseName) : Nat := name.base.val

/-- The native raw view of a named base constant. -/
def BaseName.raw (name : BaseName) : Raw := BitVec.ofNat 64 name.nat

/-- The signed mathematical view of a named base constant. -/
def BaseName.int (name : BaseName) : Int := Int.ofNat name.nat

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

/-- A native signed C `int`, retaining its exact 32-bit representation. -/
structure CInt where
  raw : BitVec 32
  deriving DecidableEq, Repr

/-- The signed mathematical view of a C `int` bit pattern. -/
def CInt.signed (value : CInt) : Int := value.raw.toInt

/-- The unsigned bit-pattern view of a C `int`. -/
def CInt.unsigned (value : CInt) : Nat := value.raw.toNat

/-- Encode a normalized base value as a signed C `int` bit pattern. -/
def encodeCInt (value : Base) : CInt := ⟨BitVec.ofNat 32 value.val⟩

/-- The signed C `int` view of a named base constant. -/
def BaseName.cInt (name : BaseName) : CInt := ⟨BitVec.ofNat 32 name.nat⟩

/-- A C `int` rejected by the base codec, preserving its exact raw bits. -/
inductive CIntDecodeError where
  | unsupported (raw : BitVec 32)
  deriving DecidableEq, Repr

/-- Decode a signed C `int`, preserving the raw word on rejection. -/
def decodeCInt (value : CInt) : Except CIntDecodeError Base :=
  if h : value.unsigned < 8 then
    .ok ⟨value.unsigned, h⟩
  else .error (.unsupported value.raw)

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

/-- Linux `PROT_SEM`, retained as an extension outside `Base`. -/
def PROT_SEM : Extension := .sem
/-- Linux `PROT_GROWSDOWN`, retained as an extension outside `Base`. -/
def PROT_GROWSDOWN : Extension := .growsDown
/-- Linux `PROT_GROWSUP`, retained as an extension outside `Base`. -/
def PROT_GROWSUP : Extension := .growsUp

/-! ## Extension named views -/

/-- The native raw view of a named extension constant. -/
def Extension.raw (value : Extension) : Raw := extensionRaw value

/-- The unsigned natural-number view of a named extension constant. -/
def Extension.nat (value : Extension) : Nat := value.raw.toNat

/-- The signed mathematical view of a named extension constant. -/
def Extension.int (value : Extension) : Int := Int.ofNat value.nat

/-- The signed C `int` bit-pattern view of a named extension constant. -/
def Extension.cInt (value : Extension) : CInt :=
  ⟨BitVec.ofNat 32 value.nat⟩

/-- Recognize one exact extension-only word while retaining the input word.
Mixed base and extension flags remain outside this recognizer. -/
def decodeExtension (raw : Raw) : Option (Extension × Raw) :=
  if raw = extensionRaw .sem then some (.sem, raw)
  else if raw = extensionRaw .growsDown then some (.growsDown, raw)
  else if raw = extensionRaw .growsUp then some (.growsUp, raw)
  else none

end Silmaril.Machine.Abi.Linux.Prot
