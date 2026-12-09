module

public import Silmaril.Machine.Abi.Linux.Prot.Defs

/-!
# Linux mmap option words

This is an opt-in value codec for native x86-64 Linux v6.16 `mmap` flags and
the POSIX.1-2024 names exposed by glibc 2.40. POSIX names and qualifiers are
listed without portable numeric values. Linux values are a separate native
profile. This module recognizes representation only. It does not model C to
kernel marshalling, syscall acceptance, privilege, or mapping effects.

The Linux low field is `raw & MAP_TYPE`. Linux v6.16 defines shared, private,
shared-validate, and droppable selectors at 1, 2, 3, and 8. Every other tag,
including zero, remains an unknown tag. `MAP_HUGETLB` makes bits 26 through 31
a six-bit huge-page log2 field. Without it, bit 26 is the UAPI
`MAP_UNINITIALIZED` name and bits 27 through 31 remain residual bits. This
context split avoids interpreting those bits twice.

Sources checked:

* POSIX Issue 8 `<sys/mman.h>` and `mmap`:
  <https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/sys_mman.h.html>,
  <https://pubs.opengroup.org/onlinepubs/9799919799/functions/mmap.html>
* Linux v6.16 UAPI:
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/include/uapi/linux/mman.h>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/include/uapi/asm-generic/hugetlb_encode.h>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/include/uapi/asm-generic/mman-common.h>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/include/uapi/asm-generic/mman.h>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/arch/x86/include/uapi/asm/mman.h>,
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/arch/x86/kernel/sys_x86_64.c>
* glibc immutable `glibc-2.40` Linux exposure:
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/sysdeps/unix/sysv/linux/bits/mman-linux.h>,
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/sysdeps/unix/sysv/linux/bits/mman-map-flags-generic.h>,
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/sysdeps/unix/sysv/linux/x86/bits/mman.h>,
  <https://raw.githubusercontent.com/bminor/glibc/glibc-2.40/sysdeps/unix/sysv/linux/mmap64.c>
* Linux v6.16 distinction between recognition and acceptance:
  <https://raw.githubusercontent.com/torvalds/linux/v6.16/mm/mmap.c>

The native Linux syscall declaration uses full-width unsigned-long words,
while POSIX and glibc declare `prot`, `flags`, and `fd` as C `int`. The C path
below reads `CInt.raw` directly and never widens its signed `Int` view.

The encoder recombines the decoded map-type field, recognized qualifier bits,
the context-selected huge-page or `MAP_UNINITIALIZED` field, and residual bits.

The generic legacy names include `MAP_GROWSDOWN`, `MAP_DENYWRITE`,
`MAP_EXECUTABLE`, `MAP_LOCKED`, and `MAP_NORESERVE`, with the generic
population and synchronization qualifiers kept as distinct bits. `MAP_FILE`
is the zero alias and contributes no bit. `MAP_ANON` aliases
`MAP_ANONYMOUS`. `MAP_32BIT` and `MAP_ABOVE4G` are x86 UAPI additions. Their
availability through a glibc translation unit follows the selected system
header and architecture, so the native x86 profile keeps them separate from
portable POSIX names. `MAP_UNINITIALIZED` is retained as a UAPI name and is
configuration-sensitive. None of these declarations asserts runtime support.

glibc 2.40 x86 `bits/mman.h` lines 27-28 export both `MAP_32BIT` and
`MAP_ABOVE4G` without a `__USE_MISC` guard. Its line 35 includes the generic
qualifier header. Linux UAPI `MAP_DROPPABLE` and `MAP_UNINITIALIZED` remain
profile-specific UAPI names. The native Linux declaration at lines 82-84 of
`arch/x86/kernel/sys_x86_64.c` takes unsigned-long words. glibc `mmap64.c`
keeps the C wrapper's signed `int` flags parameter. The UAPI huge-page field
comes from `asm-generic/hugetlb_encode.h` bits 26-31 and its six-bit log2
encoding.
-/

@[expose] public section

namespace Silmaril.Machine.Abi.Linux.Mmap

open Silmaril.Machine.Abi.Linux.Prot (CInt)

abbrev Raw := BitVec 64

/-! ## POSIX names without numeric claims -/

inductive PosixName where
  | anon
  | anonymous
  | fixed
  | privateName
  | sharedName
  deriving DecidableEq, Repr

/-! ## Linux mapping type -/

abbrev MapType := Fin 16

def MapType.nat (value : MapType) : Nat := value.val
def MapType.int (value : MapType) : Int := value.nat
def MapType.raw (value : MapType) : Raw := BitVec.ofNat 64 value.nat
def MapType.cInt (value : MapType) : CInt := ⟨BitVec.ofNat 32 value.nat⟩

def MAP_SHARED : MapType := ⟨1, by decide⟩
def MAP_PRIVATE : MapType := ⟨2, by decide⟩
def MAP_SHARED_VALIDATE : MapType := ⟨3, by decide⟩
def MAP_DROPPABLE : MapType := ⟨8, by decide⟩

/-! ## Linux qualifier constants -/

inductive Qualifier where
  | fixed
  | anonymous
  | growDown
  | denyWrite
  | executable
  | locked
  | noReserve
  | populate
  | nonblock
  | stack
  | hugeTLB
  | sync
  | fixedNoReplace
  | map32Bit
  | above4G
  | uninitialized
  deriving DecidableEq, Repr

def qualifierCode : Qualifier → Nat
  | .fixed => 0x10
  | .anonymous => 0x20
  | .growDown => 0x100
  | .denyWrite => 0x800
  | .executable => 0x1000
  | .locked => 0x2000
  | .noReserve => 0x4000
  | .populate => 0x8000
  | .nonblock => 0x10000
  | .stack => 0x20000
  | .hugeTLB => 0x40000
  | .sync => 0x80000
  | .fixedNoReplace => 0x100000
  | .map32Bit => 0x40
  | .above4G => 0x80
  | .uninitialized => 0x4000000

def Qualifier.nat (value : Qualifier) : Nat := qualifierCode value
def Qualifier.int (value : Qualifier) : Int := value.nat
def Qualifier.raw (value : Qualifier) : Raw := BitVec.ofNat 64 value.nat
def Qualifier.cInt (value : Qualifier) : CInt := ⟨BitVec.ofNat 32 value.nat⟩

def MAP_FIXED : Qualifier := .fixed
def MAP_ANONYMOUS : Qualifier := .anonymous
def MAP_ANON : Qualifier := MAP_ANONYMOUS
def MAP_GROWSDOWN : Qualifier := .growDown
def MAP_DENYWRITE : Qualifier := .denyWrite
def MAP_EXECUTABLE : Qualifier := .executable
def MAP_LOCKED : Qualifier := .locked
def MAP_NORESERVE : Qualifier := .noReserve
def MAP_POPULATE : Qualifier := .populate
def MAP_NONBLOCK : Qualifier := .nonblock
def MAP_STACK : Qualifier := .stack
def MAP_HUGETLB : Qualifier := .hugeTLB
def MAP_SYNC : Qualifier := .sync
def MAP_FIXED_NOREPLACE : Qualifier := .fixedNoReplace
def MAP_32BIT : Qualifier := .map32Bit
def MAP_ABOVE4G : Qualifier := .above4G

def MAP_FILE : Raw := BitVec.ofNat 64 0
def MAP_TYPE : Raw := BitVec.ofNat 64 0xf
def MAP_UNINITIALIZED : Qualifier := .uninitialized
def MAP_HUGE_SHIFT : Nat := 26
def MAP_HUGE_MASK : Raw := BitVec.ofNat 64 0x3f
def hugeFieldMask : Raw := BitVec.ofNat 64 (0x3f <<< MAP_HUGE_SHIFT)

/-! ## Huge-page size field -/

abbrev HugeCode := BitVec 6

def HugeCode.nat (code : HugeCode) : Nat := code.toNat
/- The `int` view is the six-bit exponent. `raw` and `cInt` are the encoded
   flag-word views after shifting that exponent to bits 26 through 31. -/
def HugeCode.int (code : HugeCode) : Int := code.nat
def HugeCode.raw (code : HugeCode) : Raw :=
  (BitVec.zeroExtend 64 code) <<< MAP_HUGE_SHIFT
def HugeCode.cInt (code : HugeCode) : CInt :=
  ⟨BitVec.truncate 32 code.raw⟩

def MAP_HUGE_16KB : HugeCode := BitVec.ofNat 6 14
def MAP_HUGE_64KB : HugeCode := BitVec.ofNat 6 16
def MAP_HUGE_512KB : HugeCode := BitVec.ofNat 6 19
def MAP_HUGE_1MB : HugeCode := BitVec.ofNat 6 20
def MAP_HUGE_2MB : HugeCode := BitVec.ofNat 6 21
def MAP_HUGE_8MB : HugeCode := BitVec.ofNat 6 23
def MAP_HUGE_16MB : HugeCode := BitVec.ofNat 6 24
def MAP_HUGE_32MB : HugeCode := BitVec.ofNat 6 25
def MAP_HUGE_256MB : HugeCode := BitVec.ofNat 6 28
def MAP_HUGE_512MB : HugeCode := BitVec.ofNat 6 29
def MAP_HUGE_1GB : HugeCode := BitVec.ofNat 6 30
def MAP_HUGE_2GB : HugeCode := BitVec.ofNat 6 31
def MAP_HUGE_16GB : HugeCode := BitVec.ofNat 6 34

/-! ## Decomposed native words -/

structure Qualifiers where
  bits : Raw
  deriving DecidableEq, Repr

def Qualifiers.raw (value : Qualifiers) : Raw := value.bits

structure Flags where
  type : MapType
  qualifiers : Qualifiers
  hugeBits : Raw
  mapUninitialized : Bool
  residual : Raw
  deriving DecidableEq, Repr

def mapTypeOf (raw : Raw) : MapType :=
  ⟨(raw &&& MAP_TYPE).toNat, by
    rw [BitVec.toNat_and]
    have h' := Nat.and_le_right (n := raw.toNat) (m := MAP_TYPE.toNat)
    simp [MAP_TYPE, BitVec.toNat_ofNat] at h' ⊢
    omega⟩

def hasBit (raw mask : Raw) : Bool := decide (raw &&& mask ≠ 0)

def hasHuge (raw : Raw) : Bool := hasBit raw MAP_HUGETLB.raw

def hasUninitialized (raw : Raw) : Bool := hasBit raw MAP_UNINITIALIZED.raw

def qualifierMask : Raw :=
  MAP_FIXED.raw ||| MAP_ANONYMOUS.raw ||| MAP_GROWSDOWN.raw ||| MAP_DENYWRITE.raw |||
    MAP_EXECUTABLE.raw ||| MAP_LOCKED.raw ||| MAP_NORESERVE.raw ||| MAP_POPULATE.raw |||
    MAP_NONBLOCK.raw ||| MAP_STACK.raw ||| MAP_HUGETLB.raw ||| MAP_SYNC.raw |||
    MAP_FIXED_NOREPLACE.raw ||| MAP_32BIT.raw ||| MAP_ABOVE4G.raw

def mapTypeRaw (value : MapType) : Raw := BitVec.ofNat 64 value.nat

def decode (raw : Raw) : Flags :=
  let uninitialized := if hasHuge raw = true then false else hasUninitialized raw
  let known := MAP_TYPE ||| qualifierMask |||
    if hasHuge raw = true then hugeFieldMask else
      if uninitialized = true then MAP_UNINITIALIZED.raw else 0
  { type := mapTypeOf raw
    qualifiers := ⟨raw &&& qualifierMask⟩
    hugeBits := if hasHuge raw = true then raw &&& hugeFieldMask else 0
    mapUninitialized := uninitialized
    residual := raw &&& ~~~known }

def Flags.hugePage (value : Flags) : Option HugeCode :=
  if value.qualifiers.bits &&& MAP_HUGETLB.raw = 0 then none
  else some (BitVec.truncate 6 (value.hugeBits >>> MAP_HUGE_SHIFT))

def encode (value : Flags) : Raw :=
  mapTypeRaw value.type ||| value.qualifiers.raw ||| value.hugeBits |||
    (if value.mapUninitialized then MAP_UNINITIALIZED.raw else 0) ||| value.residual

def decodeCInt (value : CInt) : Flags := decode (BitVec.zeroExtend 64 value.raw)

def encodeCInt (value : Flags) : CInt :=
  ⟨BitVec.truncate 32 (encode value)⟩

end Silmaril.Machine.Abi.Linux.Mmap
