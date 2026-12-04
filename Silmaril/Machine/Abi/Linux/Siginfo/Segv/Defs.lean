module

public import Silmaril.Machine.Abi.Linux.CInt.Defs

/-!
# Linux x86-64 SIGSEGV `si_code` codec

This is an opt-in value codec for the native x86-64 Linux v6.16 `si_code`
field when the surrounding signal context is `SIGSEGV`. It keeps generic
`SI_*` provenance codes separate from signal-specific `SEGV_*` identifiers.
The generic table includes Linux UAPI values that are not all exposed by the
glibc public constants header. `SI_KERNEL` is the positive kernel sentinel at
128. The x86 profile declares `SEGV_MAPERR`, `SEGV_ACCERR`, `SEGV_BNDERR`, and
`SEGV_PKUERR` at slots 1 through 4. Slot 4 is the x86 protection-key profile
case. The x86 page-fault path directly emits MAPERR, ACCERR, and PKUERR, while
BNDERR is available through the kernel's signal helper.

Every input is a signed 32-bit C integer with its raw bits retained. Unknown
codes return `unknown raw`, preserving the exact input. `decodeSigsegv` is
SIGSEGV-specific and does not dispatch arbitrary signals or infer a signal
context from the code.

POSIX.1-2024 requires `SIGSEGV`, `siginfo_t`, and the `si_code` and `si_addr`
members, and names `SEGV_MAPERR` and `SEGV_ACCERR` without assigning portable
numeric values. Linux v6.16 UAPI supplies the numeric tables used here.
glibc 2.40 exposes only part of the Linux table through its public constants
header. No POSIX numeric claim is made.

Sources:

* POSIX Issue 8 signal header:
  <https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/signal.h.html>
* Linux v6.16 generic and x86 UAPI:
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/include/uapi/asm-generic/siginfo.h>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/arch/x86/include/uapi/asm/siginfo.h>
* Linux v6.16 x86 fault emissions and signal handling:
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/arch/x86/mm/fault.c>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/kernel/signal.c>
* glibc 2.40 public constants and x86 layout:
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/bits/siginfo-consts.h>,
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/sysdeps/unix/sysv/linux/bits/types/siginfo_t.h>,
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/sysdeps/unix/sysv/linux/x86/bits/siginfo-arch.h>

No signal delivery, fault semantics, siginfo layout, or runtime behavior is
modeled here.
-/

@[expose] public section

namespace Silmaril.Machine.Abi.Linux.Siginfo.Segv

open Silmaril.Machine.Abi.Linux (CInt)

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
  deriving DecidableEq, Repr

/-- The one numeric source for the native x86-64 Linux `SEGV_*` identifiers. -/
def segvInt : SegvName → Int
  | .mapErr => 1
  | .accErr => 2
  | .bndErr => 3
  | .pkuErr => 4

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

def genericNames : List GenericName :=
  [.user, .kernel, .queue, .timer, .mesgq, .asyncio, .sigio, .tkill, .dethread, .asyncnl]

def segvNames : List SegvName := [.mapErr, .accErr, .bndErr, .pkuErr]

def genericOf (code : Int) : Option GenericName :=
  genericNames.find? fun name => genericInt name = code

def segvOf (code : Int) : Option SegvName :=
  segvNames.find? fun name => segvInt name = code

/-- Decode a code in the explicitly fixed `SIGSEGV` context. -/
def decodeSigsegv (raw : CInt) : Decoded :=
  match genericOf raw.signed with
  | some name => .known (.generic name) raw
  | none =>
    match segvOf raw.signed with
    | some name => .known (.segv name) raw
    | none => .unknown raw

end Silmaril.Machine.Abi.Linux.Siginfo.Segv
