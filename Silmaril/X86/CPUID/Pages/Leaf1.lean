module

public import Silmaril.X86.CPUID.Pages.Word

/-!
# CPUID leaf 1: version, topology hints and feature bits

The four words stay lossless.  The named accessors are typed views over those
words, so reserved and unrecognized bits are never discarded.
-/

@[expose] public section

namespace Silmaril.X86.CPUID.Pages

namespace Leaf1Eax

def field (x : Word32) (lo width : Nat) : UInt32 :=
  UInt32.ofBitVec (x.value.extractLsb' lo width |>.setWidth 32)
def bit (x : Word32) (n : Nat) : Bool := x.bit n

def stepping (x : Word32) : UInt32 := field x 0 4
def model (x : Word32) : UInt32 := field x 4 4
def family (x : Word32) : UInt32 := field x 8 4
def processorType (x : Word32) : UInt32 := field x 12 2
def extendedModel (x : Word32) : UInt32 := field x 16 4
def extendedFamily (x : Word32) : UInt32 := field x 20 8

def knownMask : Word32 := BitSet.ofNat 32 (0x0fff3fff)
def reserved (x : Word32) : Word32 := x.and knownMask.not

end Leaf1Eax

namespace Leaf1Ebx

def field (x : Word32) (lo width : Nat) : UInt32 :=
  UInt32.ofBitVec (x.value.extractLsb' lo width |>.setWidth 32)
def bit (x : Word32) (n : Nat) : Bool := x.bit n

def brandIndex (x : Word32) : UInt32 := field x 0 8
def clflushLineSize (x : Word32) : UInt32 := field x 8 8
def logicalProcessors (x : Word32) : UInt32 := field x 16 8
def initialApicId (x : Word32) : UInt32 := field x 24 8

def knownMask : Word32 := BitSet.ofNat 32 0xffffffff
def reserved (x : Word32) : Word32 := x.and knownMask.not

end Leaf1Ebx

namespace Leaf1Ecx

def bit (x : Word32) (n : Nat) : Bool := x.bit n

def sse3 (x : Word32) := bit x 0
def pclmulqdq (x : Word32) := bit x 1
def dtes64 (x : Word32) := bit x 2
def monitor (x : Word32) := bit x 3
def dsCpl (x : Word32) := bit x 4
def vmx (x : Word32) := bit x 5
def smx (x : Word32) := bit x 6
def est (x : Word32) := bit x 7
def tm2 (x : Word32) := bit x 8
def ssse3 (x : Word32) := bit x 9
def cnxtId (x : Word32) := bit x 10
def sdbg (x : Word32) := bit x 11
def fma (x : Word32) := bit x 12
def cmpxchg16b (x : Word32) := bit x 13
def xtpr (x : Word32) := bit x 14
def pdcm (x : Word32) := bit x 15
def pcid (x : Word32) := bit x 17
def dca (x : Word32) := bit x 18
def sse41 (x : Word32) := bit x 19
def sse42 (x : Word32) := bit x 20
def x2apic (x : Word32) := bit x 21
def movbe (x : Word32) := bit x 22
def popcnt (x : Word32) := bit x 23
def tscDeadline (x : Word32) := bit x 24
def aesni (x : Word32) := bit x 25
def xsave (x : Word32) := bit x 26
def osxsave (x : Word32) := bit x 27
def avx (x : Word32) := bit x 28
def f16c (x : Word32) := bit x 29
def rdrand (x : Word32) := bit x 30
def hypervisor (x : Word32) := bit x 31

def knownMask : Word32 := BitSet.ofNat 32 0xfffeffff
def reserved (x : Word32) : Word32 := x.and knownMask.not

end Leaf1Ecx

namespace Leaf1Edx

def bit (x : Word32) (n : Nat) : Bool := x.bit n

def fpu (x : Word32) := bit x 0
def vme (x : Word32) := bit x 1
def de (x : Word32) := bit x 2
def pse (x : Word32) := bit x 3
def tsc (x : Word32) := bit x 4
def msr (x : Word32) := bit x 5
def pae (x : Word32) := bit x 6
def mce (x : Word32) := bit x 7
def cx8 (x : Word32) := bit x 8
def apic (x : Word32) := bit x 9
def sep (x : Word32) := bit x 11
def mtrr (x : Word32) := bit x 12
def pge (x : Word32) := bit x 13
def mca (x : Word32) := bit x 14
def cmov (x : Word32) := bit x 15
def pat (x : Word32) := bit x 16
def pse36 (x : Word32) := bit x 17
def psn (x : Word32) := bit x 18
def clfsh (x : Word32) := bit x 19
def ds (x : Word32) := bit x 21
def acpi (x : Word32) := bit x 22
def mmx (x : Word32) := bit x 23
def fxsr (x : Word32) := bit x 24
def sse (x : Word32) := bit x 25
def sse2 (x : Word32) := bit x 26
def ss (x : Word32) := bit x 27
def htt (x : Word32) := bit x 28
def tm (x : Word32) := bit x 29
def pbe (x : Word32) := bit x 31

def knownMask : Word32 := BitSet.ofNat 32 0xebdffbff
def reserved (x : Word32) : Word32 := x.and knownMask.not

end Leaf1Edx

/-- A typed leaf-1 result. -/
structure Leaf1Page where
  eax : Word32
  ebx : Word32
  ecx : Word32
  edx : Word32
  deriving DecidableEq, Repr

namespace Leaf1Page

def toWords (x : Leaf1Page) : CPUIDWords :=
  ⟨UInt32.ofBitSet x.eax, UInt32.ofBitSet x.ebx,
    UInt32.ofBitSet x.ecx, UInt32.ofBitSet x.edx⟩
def ofWords (w : CPUIDWords) : Leaf1Page :=
  ⟨UInt32.toBitSet w.eax, UInt32.toBitSet w.ebx,
    UInt32.toBitSet w.ecx, UInt32.toBitSet w.edx⟩
def toLeaf1 (x : Leaf1Page) : CPUID.Leaf1 :=
  ⟨UInt32.ofBitSet x.eax, UInt32.ofBitSet x.ebx,
    UInt32.ofBitSet x.ecx, UInt32.ofBitSet x.edx⟩
def ofLeaf1 (x : CPUID.Leaf1) : Leaf1Page :=
  ⟨UInt32.toBitSet x.eax, UInt32.toBitSet x.ebx,
    UInt32.toBitSet x.ecx, UInt32.toBitSet x.edx⟩

@[simp] theorem of_to (x : Leaf1Page) : ofWords (toWords x) = x := by
  cases x
  simp only [ofWords, toWords, UInt32.to_ofBitSet]

@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := by
  cases w
  simp only [ofWords, toWords, UInt32.of_toBitSet]

@[simp] theorem ofLeaf1_toLeaf1 (x : Leaf1Page) : ofLeaf1 (toLeaf1 x) = x := by
  cases x
  simp only [ofLeaf1, toLeaf1, UInt32.to_ofBitSet]

@[simp] theorem toLeaf1_ofLeaf1 (x : CPUID.Leaf1) : toLeaf1 (ofLeaf1 x) = x := by
  cases x
  simp only [ofLeaf1, toLeaf1, UInt32.of_toBitSet]

end Leaf1Page

end Silmaril.X86.CPUID.Pages
