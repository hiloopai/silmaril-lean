module

public import Silmaril.Machine.Abi.Linux.Prot.Defs

/-!
# Linux x86-64 SIGSEGV `si_code` codec

This is an opt-in value codec for the native x86-64 Linux v6.16 `si_code`
field when the surrounding signal context is `SIGSEGV`. It keeps generic
`SI_*` provenance codes separate from signal-specific `SEGV_*` identifiers.
The generic table includes Linux UAPI values. `SI_KERNEL` is the positive
kernel sentinel at 128. The x86-visible Linux UAPI table declares all
`SEGV_*` identifiers at slots 1 through 10. Slot 4 is the x86 protection-key
profile case. Slots 5 through 9 are cross-architecture declarations in this
x86-visible header and are not claimed as x86 emissions. `SEGV_CPERR` at slot
10 is emitted by x86 CET. The x86 page-fault path emits MAPERR, ACCERR, and
PKUERR. BNDERR is constructed by the kernel signal helper and is kept distinct
from those page-fault sites.

Every input is a signed 32-bit C integer with its raw bits retained. Unknown
codes return `unknown raw`, preserving the exact input. `decodeSigsegv` is
SIGSEGV-specific and does not dispatch arbitrary signals or infer a signal
context from the code. The reusable `CInt` value is kept in the existing
`Silmaril.Machine.Abi.Linux.Prot` leaf, so this codec introduces no duplicate
32-bit wrapper.

POSIX.1-2024 requires `SIGSEGV`, `siginfo_t`, and the `si_code` and `si_addr`
members, and names `SEGV_MAPERR` and `SEGV_ACCERR` without assigning portable
numeric values. Linux v6.16 UAPI supplies the numeric tables used here.
glibc 2.40 exposes the generic named codes, including `SI_DETHREAD` and
`SI_ASYNCNL`, and the `SEGV_*` table through feature-guarded constants in its
Linux sysdeps header. No POSIX numeric claim is made.

Sources:

* POSIX Issue 8 signal header:
  <https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/signal.h.html>
* Linux v6.16 generic and x86 UAPI:
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/include/uapi/asm-generic/siginfo.h>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/arch/x86/include/uapi/asm/siginfo.h>
* Linux v6.16 x86 fault emissions and signal handling:
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/arch/x86/mm/fault.c>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/arch/x86/kernel/cet.c>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/kernel/signal.c>
* glibc 2.40 public constants and x86 layout:
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/sysdeps/unix/sysv/linux/bits/siginfo-consts.h>,
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/sysdeps/unix/sysv/linux/bits/types/siginfo_t.h>,
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/sysdeps/unix/sysv/linux/x86/bits/siginfo-arch.h>

No signal delivery, fault semantics, siginfo layout, or runtime behavior is
modeled here.
-/

@[expose] public section

namespace Silmaril.Machine.Abi.Linux.Siginfo.Segv

open Silmaril.Machine.Abi.Linux.Prot (CInt)

/-! ## Pinned x86-64 Linux numeric tables -/

/-- Generic Linux `si_code` identifiers. -/
inductive GenericName where
  | user
  | kernel
  | queue
  | timer
  | mesgq
  | asyncio
  | sigio
  | tkill
  | dethread
  | asyncnl
  deriving DecidableEq, Repr

/-- The one numeric source for generic Linux `SI_*` identifiers. -/
def genericInt : GenericName → Int
  | .user => 0
  | .kernel => 128
  | .queue => -1
  | .timer => -2
  | .mesgq => -3
  | .asyncio => -4
  | .sigio => -5
  | .tkill => -6
  | .dethread => -7
  | .asyncnl => -60

/-- Native x86-64 Linux SIGSEGV identifiers. -/
inductive SegvName where
  | mapErr
  | accErr
  | bndErr
  | pkuErr
  | accAdi
  | adiDerr
  | adiPerr
  | mteaErr
  | mtesErr
  | cpErr
  deriving DecidableEq, Repr

/-- The one numeric source for the native x86-64 Linux `SEGV_*` identifiers. -/
def segvInt : SegvName → Int
  | .mapErr => 1
  | .accErr => 2
  | .bndErr => 3
  | .pkuErr => 4
  | .accAdi => 5
  | .adiDerr => 6
  | .adiPerr => 7
  | .mteaErr => 8
  | .mtesErr => 9
  | .cpErr => 10

/-- The pinned Linux signal number for the surrounding context. -/
def SIGSEGV : Nat := 11

/-- A named generic code as a signed C integer. -/
def genericCInt (name : GenericName) : CInt :=
  ⟨BitVec.ofInt 32 (genericInt name)⟩

/-- A named SIGSEGV code as a signed C integer. -/
def segvCInt (name : SegvName) : CInt :=
  ⟨BitVec.ofInt 32 (segvInt name)⟩

/-- Linux `SI_USER`. -/
def SI_USER : CInt := genericCInt .user
/-- Linux `SI_KERNEL`. -/
def SI_KERNEL : CInt := genericCInt .kernel
/-- Linux `SI_QUEUE`. -/
def SI_QUEUE : CInt := genericCInt .queue
/-- Linux `SI_TIMER`. -/
def SI_TIMER : CInt := genericCInt .timer
/-- Linux `SI_MESGQ`. -/
def SI_MESGQ : CInt := genericCInt .mesgq
/-- Linux `SI_ASYNCIO`. -/
def SI_ASYNCIO : CInt := genericCInt .asyncio
/-- Linux `SI_SIGIO`. -/
def SI_SIGIO : CInt := genericCInt .sigio
/-- Linux `SI_TKILL`. -/
def SI_TKILL : CInt := genericCInt .tkill
/-- Linux `SI_DETHREAD`. -/
def SI_DETHREAD : CInt := genericCInt .dethread
/-- Linux `SI_ASYNCNL`. -/
def SI_ASYNCNL : CInt := genericCInt .asyncnl

/-- Linux `SEGV_MAPERR`. -/
def SEGV_MAPERR : CInt := segvCInt .mapErr
/-- Linux `SEGV_ACCERR`. -/
def SEGV_ACCERR : CInt := segvCInt .accErr
/-- Linux `SEGV_BNDERR`. -/
def SEGV_BNDERR : CInt := segvCInt .bndErr
/-- x86 protection-key `SEGV_PKUERR`, the slot-4 profile case. -/
def SEGV_PKUERR : CInt := segvCInt .pkuErr
/-- Cross-architecture UAPI declaration `SEGV_ACCADI`, slot 5. -/
def SEGV_ACCADI : CInt := segvCInt .accAdi
/-- Cross-architecture UAPI declaration `SEGV_ADIDERR`, slot 6. -/
def SEGV_ADIDERR : CInt := segvCInt .adiDerr
/-- Cross-architecture UAPI declaration `SEGV_ADIPERR`, slot 7. -/
def SEGV_ADIPERR : CInt := segvCInt .adiPerr
/-- Cross-architecture UAPI declaration `SEGV_MTEAERR`, slot 8. -/
def SEGV_MTEAERR : CInt := segvCInt .mteaErr
/-- Cross-architecture UAPI declaration `SEGV_MTESERR`, slot 9. -/
def SEGV_MTESERR : CInt := segvCInt .mtesErr
/-- x86 CET control-protection fault `SEGV_CPERR`, slot 10. -/
def SEGV_CPERR : CInt := segvCInt .cpErr

/-! ## Contextual decoding -/

/-- A known code in the SIGSEGV context. -/
inductive Known where
  | generic (name : GenericName)
  | segv (name : SegvName)
  deriving DecidableEq, Repr

/-- A decoded code, retaining the original C word on every result. -/
inductive Decoded where
  | known (kind : Known) (raw : CInt)
  | unknown (raw : CInt)
  deriving DecidableEq, Repr

/-- The exact C word retained by either decoded result variant. -/
def Decoded.raw : Decoded → CInt
  | .known _ raw | .unknown raw => raw

def genericNames : List GenericName :=
  [.user, .kernel, .queue, .timer, .mesgq, .asyncio, .sigio, .tkill, .dethread, .asyncnl]

def segvNames : List SegvName :=
  [.mapErr, .accErr, .bndErr, .pkuErr, .accAdi, .adiDerr, .adiPerr, .mteaErr, .mtesErr, .cpErr]

def genericOf (code : Int) : Option GenericName :=
  genericNames.find? fun name => genericInt name = code

def segvOf (code : Int) : Option SegvName :=
  segvNames.find? fun name => segvInt name = code

/-- Encode a known generic or SIGSEGV identifier as its C word. -/
def encodeKnown : Known → CInt
  | .generic name => genericCInt name
  | .segv name => segvCInt name

/-- Decode a code in the explicitly fixed `SIGSEGV` context. -/
def decodeSigsegv (raw : CInt) : Decoded :=
  match genericOf raw.signed with
  | some name => .known (.generic name) raw
  | none =>
    match segvOf raw.signed with
    | some name => .known (.segv name) raw
    | none => .unknown raw

end Silmaril.Machine.Abi.Linux.Siginfo.Segv
