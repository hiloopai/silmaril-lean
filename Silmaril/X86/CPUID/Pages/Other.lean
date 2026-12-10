module

public import Silmaril.X86.CPUID.Pages.Leaf0
public import Silmaril.X86.CPUID.Pages.Leaf1

/-!
# Typed CPUID pages beyond leaves 0 and 1

This module gives named, lossless views for the common basic, structured,
topology, XSAVE, timing, brand-string and AMD pages.  The decoder is deliberately
conservative: an unknown leaf or subleaf is returned as `RawPage`.
-/

@[expose] public section

namespace Silmaril.X86.CPUID.Pages

/-- Common lossless conversion interface for a typed CPUID page. -/
class WordCodec (α : Type) where
  toWords : α → CPUIDWords
  ofWords : CPUIDWords → α
  of_to : ∀ x, ofWords (toWords x) = x
  to_of : ∀ w, toWords (ofWords w) = w

namespace WordCodec

def encode {α : Type} [WordCodec α] (x : α) : CPUIDWords := WordCodec.toWords x
def decode {α : Type} [WordCodec α] (w : CPUIDWords) : α := WordCodec.ofWords w

end WordCodec

instance : WordCodec Leaf0Page where
  toWords := Leaf0Page.toWords
  ofWords := Leaf0Page.ofWords
  of_to := Leaf0Page.of_to
  to_of := Leaf0Page.to_of

instance : WordCodec Leaf1Page where
  toWords := Leaf1Page.toWords
  ofWords := Leaf1Page.ofWords
  of_to := Leaf1Page.of_to
  to_of := Leaf1Page.to_of

/-- A word-pair interpreted as a 64-bit quantity, with the low word first. -/
def uint64OfWords (lo hi : UInt32) : UInt64 :=
  UInt64.ofNat (lo.toNat + 4294967296 * hi.toNat)

def lowWord (x : UInt64) : UInt32 := UInt32.ofNat (x.toNat % 4294967296)
def highWord (x : UInt64) : UInt32 := UInt32.ofNat ((x.toNat / 4294967296) % 4294967296)

structure DeterministicCachePage where
  eax : Word32
  ebx : Word32
  ecx : Word32
  edx : Word32
  deriving DecidableEq, Repr

namespace DeterministicCachePage

def toWords (x : DeterministicCachePage) : CPUIDWords :=
  ⟨UInt32.ofBitSet x.eax, UInt32.ofBitSet x.ebx,
    UInt32.ofBitSet x.ecx, UInt32.ofBitSet x.edx⟩
def ofWords (w : CPUIDWords) : DeterministicCachePage :=
  ⟨UInt32.toBitSet w.eax, UInt32.toBitSet w.ebx,
    UInt32.toBitSet w.ecx, UInt32.toBitSet w.edx⟩
def cacheType (x : DeterministicCachePage) : UInt32 := Leaf1Eax.field x.eax 0 5
def level (x : DeterministicCachePage) : UInt32 := Leaf1Eax.field x.eax 5 3
def selfInitializing (x : DeterministicCachePage) : Bool := x.eax.bit 8
def fullyAssociative (x : DeterministicCachePage) : Bool := x.eax.bit 9
def logicalProcessors (x : DeterministicCachePage) : UInt32 := Leaf1Eax.field x.eax 14 12
def maximumCores (x : DeterministicCachePage) : UInt32 := Leaf1Eax.field x.eax 26 6
def lineSize (x : DeterministicCachePage) : UInt32 := Leaf1Eax.field x.ebx 0 12
def partitions (x : DeterministicCachePage) : UInt32 := Leaf1Eax.field x.ebx 12 10
def ways (x : DeterministicCachePage) : UInt32 := Leaf1Eax.field x.ebx 22 10
def sets (x : DeterministicCachePage) : UInt32 := UInt32.ofBitSet x.ecx
def writeBackInvalidate (x : DeterministicCachePage) : Bool := x.edx.bit 0
def cacheInclusiveness (x : DeterministicCachePage) : Bool := x.edx.bit 1
def complexIndexing (x : DeterministicCachePage) : Bool := x.edx.bit 2

@[simp] theorem of_to (x : DeterministicCachePage) : ofWords (toWords x) = x := by
  cases x
  simp [toWords, ofWords]
@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := by
  cases w
  simp [toWords, ofWords]

end DeterministicCachePage

instance : WordCodec DeterministicCachePage where
  toWords := DeterministicCachePage.toWords
  ofWords := DeterministicCachePage.ofWords
  of_to := DeterministicCachePage.of_to
  to_of := DeterministicCachePage.to_of

structure StructuredFeaturesPage where
  eax : Word32
  ebx : Word32
  ecx : Word32
  edx : Word32
  deriving DecidableEq, Repr

namespace StructuredFeaturesPage

def toWords (x : StructuredFeaturesPage) : CPUIDWords :=
  ⟨UInt32.ofBitSet x.eax, UInt32.ofBitSet x.ebx,
    UInt32.ofBitSet x.ecx, UInt32.ofBitSet x.edx⟩
def ofWords (w : CPUIDWords) : StructuredFeaturesPage :=
  ⟨UInt32.toBitSet w.eax, UInt32.toBitSet w.ebx,
    UInt32.toBitSet w.ecx, UInt32.toBitSet w.edx⟩
def subleafType (x : StructuredFeaturesPage) : UInt32 := Leaf1Eax.field x.eax 0 5
def maxSubleaf (x : StructuredFeaturesPage) : UInt32 := Leaf1Eax.field x.eax 0 16
def avx2 (x : StructuredFeaturesPage) : Bool := x.ebx.bit 5
def bmi1 (x : StructuredFeaturesPage) : Bool := x.ebx.bit 3
def bmi2 (x : StructuredFeaturesPage) : Bool := x.ebx.bit 8
def avx512f (x : StructuredFeaturesPage) : Bool := x.ebx.bit 16
def avx512dq (x : StructuredFeaturesPage) : Bool := x.ebx.bit 17
def avx512cd (x : StructuredFeaturesPage) : Bool := x.ebx.bit 28
def avx512bw (x : StructuredFeaturesPage) : Bool := x.ebx.bit 30
def avx512vl (x : StructuredFeaturesPage) : Bool := x.ebx.bit 31
def avx512vbmi (x : StructuredFeaturesPage) : Bool := x.ecx.bit 1
def vaes (x : StructuredFeaturesPage) : Bool := x.ecx.bit 9
def vpclmulqdq (x : StructuredFeaturesPage) : Bool := x.ecx.bit 10
def serialize (x : StructuredFeaturesPage) : Bool := x.edx.bit 14
def hybrid (x : StructuredFeaturesPage) : Bool := x.edx.bit 15
def amxTile (x : StructuredFeaturesPage) : Bool := x.edx.bit 24
def amxInt8 (x : StructuredFeaturesPage) : Bool := x.edx.bit 25

@[simp] theorem of_to (x : StructuredFeaturesPage) : ofWords (toWords x) = x := by
  cases x
  simp [toWords, ofWords]
@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := by
  cases w
  simp [toWords, ofWords]

end StructuredFeaturesPage

instance : WordCodec StructuredFeaturesPage where
  toWords := StructuredFeaturesPage.toWords
  ofWords := StructuredFeaturesPage.ofWords
  of_to := StructuredFeaturesPage.of_to
  to_of := StructuredFeaturesPage.to_of

structure TopologyPage where
  eax : Word32
  ebx : Word32
  ecx : Word32
  edx : Word32
  deriving DecidableEq, Repr

namespace TopologyPage

def toWords (x : TopologyPage) : CPUIDWords :=
  ⟨UInt32.ofBitSet x.eax, UInt32.ofBitSet x.ebx,
    UInt32.ofBitSet x.ecx, UInt32.ofBitSet x.edx⟩
def ofWords (w : CPUIDWords) : TopologyPage :=
  ⟨UInt32.toBitSet w.eax, UInt32.toBitSet w.ebx,
    UInt32.toBitSet w.ecx, UInt32.toBitSet w.edx⟩
def shiftRight (x : TopologyPage) : UInt32 := Leaf1Eax.field x.eax 0 5
def logicalProcessors (x : TopologyPage) : UInt32 := UInt32.ofBitSet x.ebx
def levelNumber (x : TopologyPage) : UInt32 := Leaf1Eax.field x.ecx 0 8
def levelType (x : TopologyPage) : UInt32 := Leaf1Eax.field x.ecx 8 8
def x2ApicId (x : TopologyPage) : UInt32 := UInt32.ofBitSet x.edx

@[simp] theorem of_to (x : TopologyPage) : ofWords (toWords x) = x := by
  cases x
  simp [toWords, ofWords]
@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := by
  cases w
  simp [toWords, ofWords]

end TopologyPage

instance : WordCodec TopologyPage where
  toWords := TopologyPage.toWords
  ofWords := TopologyPage.ofWords
  of_to := TopologyPage.of_to
  to_of := TopologyPage.to_of

structure XSavePage where
  eax : Word32
  ebx : Word32
  ecx : Word32
  edx : Word32
  deriving DecidableEq, Repr

namespace XSavePage

def toWords (x : XSavePage) : CPUIDWords :=
  ⟨UInt32.ofBitSet x.eax, UInt32.ofBitSet x.ebx,
    UInt32.ofBitSet x.ecx, UInt32.ofBitSet x.edx⟩
def ofWords (w : CPUIDWords) : XSavePage :=
  ⟨UInt32.toBitSet w.eax, UInt32.toBitSet w.ebx,
    UInt32.toBitSet w.ecx, UInt32.toBitSet w.edx⟩
def xsaveAreaSize (x : XSavePage) : UInt32 := UInt32.ofBitSet x.eax
def xsaveFeatures (x : XSavePage) : UInt64 := uint64OfWords (UInt32.ofBitSet x.eax) (UInt32.ofBitSet x.edx)
def saveAreaSize (x : XSavePage) : UInt32 := UInt32.ofBitSet x.ebx
def maximumSaveAreaSize (x : XSavePage) : UInt32 := UInt32.ofBitSet x.ecx

@[simp] theorem of_to (x : XSavePage) : ofWords (toWords x) = x := by
  cases x
  simp [toWords, ofWords]
@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := by
  cases w
  simp [toWords, ofWords]

end XSavePage

instance : WordCodec XSavePage where
  toWords := XSavePage.toWords
  ofWords := XSavePage.ofWords
  of_to := XSavePage.of_to
  to_of := XSavePage.to_of

structure TimingPage where
  eax : Word32
  ebx : Word32
  ecx : Word32
  edx : Word32
  deriving DecidableEq, Repr

namespace TimingPage

def toWords (x : TimingPage) : CPUIDWords :=
  ⟨UInt32.ofBitSet x.eax, UInt32.ofBitSet x.ebx,
    UInt32.ofBitSet x.ecx, UInt32.ofBitSet x.edx⟩
def ofWords (w : CPUIDWords) : TimingPage :=
  ⟨UInt32.toBitSet w.eax, UInt32.toBitSet w.ebx,
    UInt32.toBitSet w.ecx, UInt32.toBitSet w.edx⟩
def denominator (x : TimingPage) : UInt32 := UInt32.ofBitSet x.eax
def numerator (x : TimingPage) : UInt32 := UInt32.ofBitSet x.ebx
def crystalFrequency (x : TimingPage) : UInt64 := uint64OfWords (UInt32.ofBitSet x.ecx) (UInt32.ofBitSet x.edx)

@[simp] theorem of_to (x : TimingPage) : ofWords (toWords x) = x := by
  cases x
  simp [toWords, ofWords]
@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := by
  cases w
  simp [toWords, ofWords]

end TimingPage

instance : WordCodec TimingPage where
  toWords := TimingPage.toWords
  ofWords := TimingPage.ofWords
  of_to := TimingPage.of_to
  to_of := TimingPage.to_of

/-- One 16-byte chunk of the processor brand string. -/
structure BrandChunk where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  deriving DecidableEq, Repr

namespace BrandChunk

def toWords (x : BrandChunk) : CPUIDWords := ⟨x.w0, x.w1, x.w2, x.w3⟩
def ofWords (w : CPUIDWords) : BrandChunk := ⟨w.eax, w.ebx, w.ecx, w.edx⟩
def bytes (x : BrandChunk) : List UInt8 :=
  [lowByte x.w0, byte1 x.w0, byte2 x.w0, byte3 x.w0,
   lowByte x.w1, byte1 x.w1, byte2 x.w1, byte3 x.w1,
   lowByte x.w2, byte1 x.w2, byte2 x.w2, byte3 x.w2,
   lowByte x.w3, byte1 x.w3, byte2 x.w3, byte3 x.w3]

@[simp] theorem of_to (x : BrandChunk) : ofWords (toWords x) = x := by
  cases x
  rfl
@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := by
  cases w
  rfl

end BrandChunk

instance : WordCodec BrandChunk where
  toWords := BrandChunk.toWords
  ofWords := BrandChunk.ofWords
  of_to := BrandChunk.of_to
  to_of := BrandChunk.to_of

structure AmdFeaturesPage where
  eax : Word32
  ebx : Word32
  ecx : Word32
  edx : Word32
  deriving DecidableEq, Repr

namespace AmdFeaturesPage

def toWords (x : AmdFeaturesPage) : CPUIDWords :=
  ⟨UInt32.ofBitSet x.eax, UInt32.ofBitSet x.ebx,
    UInt32.ofBitSet x.ecx, UInt32.ofBitSet x.edx⟩
def ofWords (w : CPUIDWords) : AmdFeaturesPage :=
  ⟨UInt32.toBitSet w.eax, UInt32.toBitSet w.ebx,
    UInt32.toBitSet w.ecx, UInt32.toBitSet w.edx⟩
def lahfSahf (x : AmdFeaturesPage) : Bool := x.ecx.bit 0
def svm (x : AmdFeaturesPage) : Bool := x.ecx.bit 2
def lzcnt (x : AmdFeaturesPage) : Bool := x.ecx.bit 5
def sse4a (x : AmdFeaturesPage) : Bool := x.ecx.bit 6
def misalignSse (x : AmdFeaturesPage) : Bool := x.ecx.bit 7
def prefetchw (x : AmdFeaturesPage) : Bool := x.ecx.bit 8
def syscall (x : AmdFeaturesPage) : Bool := x.edx.bit 11
def nx (x : AmdFeaturesPage) : Bool := x.edx.bit 20
def mmxExt (x : AmdFeaturesPage) : Bool := x.edx.bit 22
def rdtscp (x : AmdFeaturesPage) : Bool := x.edx.bit 27
def longMode (x : AmdFeaturesPage) : Bool := x.edx.bit 29

@[simp] theorem of_to (x : AmdFeaturesPage) : ofWords (toWords x) = x := by
  cases x
  simp [toWords, ofWords]
@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := by
  cases w
  simp [toWords, ofWords]

end AmdFeaturesPage

instance : WordCodec AmdFeaturesPage where
  toWords := AmdFeaturesPage.toWords
  ofWords := AmdFeaturesPage.ofWords
  of_to := AmdFeaturesPage.of_to
  to_of := AmdFeaturesPage.to_of

structure AmdAddressWidthPage where
  eax : Word32
  ebx : Word32
  ecx : Word32
  edx : Word32
  deriving DecidableEq, Repr

namespace AmdAddressWidthPage

def toWords (x : AmdAddressWidthPage) : CPUIDWords :=
  ⟨UInt32.ofBitSet x.eax, UInt32.ofBitSet x.ebx,
    UInt32.ofBitSet x.ecx, UInt32.ofBitSet x.edx⟩
def ofWords (w : CPUIDWords) : AmdAddressWidthPage :=
  ⟨UInt32.toBitSet w.eax, UInt32.toBitSet w.ebx,
    UInt32.toBitSet w.ecx, UInt32.toBitSet w.edx⟩
def physicalAddressBits (x : AmdAddressWidthPage) : UInt32 := Leaf1Eax.field x.eax 0 8
def linearAddressBits (x : AmdAddressWidthPage) : UInt32 := Leaf1Eax.field x.eax 8 8
def physicalCores (x : AmdAddressWidthPage) : UInt32 := Leaf1Eax.field x.ecx 0 8

@[simp] theorem of_to (x : AmdAddressWidthPage) : ofWords (toWords x) = x := by
  cases x
  simp [toWords, ofWords]
@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := by
  cases w
  simp [toWords, ofWords]

end AmdAddressWidthPage

instance : WordCodec AmdAddressWidthPage where
  toWords := AmdAddressWidthPage.toWords
  ofWords := AmdAddressWidthPage.ofWords
  of_to := AmdAddressWidthPage.of_to
  to_of := AmdAddressWidthPage.to_of


structure LegacyCacheDescriptorsPage where
  eax : Word32
  ebx : Word32
  ecx : Word32
  edx : Word32
  deriving DecidableEq, Repr

namespace LegacyCacheDescriptorsPage

def toWords (x : LegacyCacheDescriptorsPage) : CPUIDWords :=
  ⟨UInt32.ofBitSet x.eax, UInt32.ofBitSet x.ebx,
    UInt32.ofBitSet x.ecx, UInt32.ofBitSet x.edx⟩
def ofWords (w : CPUIDWords) : LegacyCacheDescriptorsPage :=
  ⟨UInt32.toBitSet w.eax, UInt32.toBitSet w.ebx,
    UInt32.toBitSet w.ecx, UInt32.toBitSet w.edx⟩
def descriptorBytes (x : LegacyCacheDescriptorsPage) : List UInt8 :=
  [lowByte (UInt32.ofBitSet x.eax), byte1 (UInt32.ofBitSet x.eax),
   byte2 (UInt32.ofBitSet x.eax), byte3 (UInt32.ofBitSet x.eax),
   lowByte (UInt32.ofBitSet x.ebx), byte1 (UInt32.ofBitSet x.ebx),
   byte2 (UInt32.ofBitSet x.ebx), byte3 (UInt32.ofBitSet x.ebx),
   lowByte (UInt32.ofBitSet x.ecx), byte1 (UInt32.ofBitSet x.ecx),
   byte2 (UInt32.ofBitSet x.ecx), byte3 (UInt32.ofBitSet x.ecx),
   lowByte (UInt32.ofBitSet x.edx), byte1 (UInt32.ofBitSet x.edx),
   byte2 (UInt32.ofBitSet x.edx), byte3 (UInt32.ofBitSet x.edx)]
@[simp] theorem of_to (x : LegacyCacheDescriptorsPage) : ofWords (toWords x) = x := by
  cases x
  simp [toWords, ofWords]
@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := by
  cases w
  simp [toWords, ofWords]
end LegacyCacheDescriptorsPage

instance : WordCodec LegacyCacheDescriptorsPage where
  toWords := LegacyCacheDescriptorsPage.toWords
  ofWords := LegacyCacheDescriptorsPage.ofWords
  of_to := LegacyCacheDescriptorsPage.of_to
  to_of := LegacyCacheDescriptorsPage.to_of

structure ProcessorFrequencyPage where
  eax : Word32
  ebx : Word32
  ecx : Word32
  edx : Word32
  deriving DecidableEq, Repr

namespace ProcessorFrequencyPage

def toWords (x : ProcessorFrequencyPage) : CPUIDWords :=
  ⟨UInt32.ofBitSet x.eax, UInt32.ofBitSet x.ebx,
    UInt32.ofBitSet x.ecx, UInt32.ofBitSet x.edx⟩
def ofWords (w : CPUIDWords) : ProcessorFrequencyPage :=
  ⟨UInt32.toBitSet w.eax, UInt32.toBitSet w.ebx,
    UInt32.toBitSet w.ecx, UInt32.toBitSet w.edx⟩
def baseMHz (x : ProcessorFrequencyPage) : UInt32 := Leaf1Eax.field x.eax 0 16
def maximumMHz (x : ProcessorFrequencyPage) : UInt32 := Leaf1Eax.field x.ebx 0 16
def busMHz (x : ProcessorFrequencyPage) : UInt32 := Leaf1Eax.field x.ecx 0 16
@[simp] theorem of_to (x : ProcessorFrequencyPage) : ofWords (toWords x) = x := by
  cases x
  simp [toWords, ofWords]
@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := by
  cases w
  simp [toWords, ofWords]
end ProcessorFrequencyPage

instance : WordCodec ProcessorFrequencyPage where
  toWords := ProcessorFrequencyPage.toWords
  ofWords := ProcessorFrequencyPage.ofWords
  of_to := ProcessorFrequencyPage.of_to
  to_of := ProcessorFrequencyPage.to_of

structure AmdCacheInfoPage where
  eax : Word32
  ebx : Word32
  ecx : Word32
  edx : Word32
  deriving DecidableEq, Repr

namespace AmdCacheInfoPage

def toWords (x : AmdCacheInfoPage) : CPUIDWords :=
  ⟨UInt32.ofBitSet x.eax, UInt32.ofBitSet x.ebx,
    UInt32.ofBitSet x.ecx, UInt32.ofBitSet x.edx⟩
def ofWords (w : CPUIDWords) : AmdCacheInfoPage :=
  ⟨UInt32.toBitSet w.eax, UInt32.toBitSet w.ebx,
    UInt32.toBitSet w.ecx, UInt32.toBitSet w.edx⟩
def l1DataLineSize (x : AmdCacheInfoPage) : UInt32 := Leaf1Eax.field x.ecx 0 8
def l1DataLinesPerTag (x : AmdCacheInfoPage) : UInt32 := Leaf1Eax.field x.ecx 8 4
def l1DataAssociativity (x : AmdCacheInfoPage) : UInt32 := Leaf1Eax.field x.ecx 16 8
def l1DataSizeKB (x : AmdCacheInfoPage) : UInt32 := Leaf1Eax.field x.ecx 24 8
def l1InstructionLineSize (x : AmdCacheInfoPage) : UInt32 := Leaf1Eax.field x.edx 0 8
def l1InstructionLinesPerTag (x : AmdCacheInfoPage) : UInt32 := Leaf1Eax.field x.edx 8 4
def l1InstructionAssociativity (x : AmdCacheInfoPage) : UInt32 := Leaf1Eax.field x.edx 16 8
def l1InstructionSizeKB (x : AmdCacheInfoPage) : UInt32 := Leaf1Eax.field x.edx 24 8
def l2LineSize (x : AmdCacheInfoPage) : UInt32 := Leaf1Eax.field x.ecx 0 8
def l2Associativity (x : AmdCacheInfoPage) : UInt32 := Leaf1Eax.field x.ecx 12 4
def l2SizeKB (x : AmdCacheInfoPage) : UInt32 := Leaf1Eax.field x.ecx 16 16
def l3LineSize (x : AmdCacheInfoPage) : UInt32 := Leaf1Eax.field x.edx 0 8
def l3Associativity (x : AmdCacheInfoPage) : UInt32 := Leaf1Eax.field x.edx 12 4
def l3Size512KB (x : AmdCacheInfoPage) : UInt32 := Leaf1Eax.field x.edx 18 14
@[simp] theorem of_to (x : AmdCacheInfoPage) : ofWords (toWords x) = x := by
  cases x
  simp [toWords, ofWords]
@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := by
  cases w
  simp [toWords, ofWords]
end AmdCacheInfoPage

instance : WordCodec AmdCacheInfoPage where
  toWords := AmdCacheInfoPage.toWords
  ofWords := AmdCacheInfoPage.ofWords
  of_to := AmdCacheInfoPage.of_to
  to_of := AmdCacheInfoPage.to_of

/-- Page identifiers accepted by the conservative decoder. -/
inductive PageId where
  | maximumBasic
  | versionInfo
  | legacyCacheDescriptors
  | deterministicCache
  | structuredFeatures
  | topology
  | xsave
  | platformQuality
  | processorTrace
  | timing
  | processorFrequency
  | deterministicAddressTranslation
  | extendedMaximum
  | brandString0
  | brandString1
  | brandString2
  | amdFeatures
  | amdL1CacheInfo
  | amdCacheInfo
  | amdAddressWidth
  | amdDeterministicCache
  deriving DecidableEq, Repr

namespace PageId

def leaf : PageId → UInt32
  | .maximumBasic => 0
  | .versionInfo => 1
  | .legacyCacheDescriptors => 2
  | .deterministicCache => 4
  | .structuredFeatures => 7
  | .topology => 0xB
  | .xsave => 0xD
  | .platformQuality => 0xF
  | .processorTrace => 0x14
  | .timing => 0x15
  | .processorFrequency => 0x16
  | .deterministicAddressTranslation => 0x18
  | .extendedMaximum => 0x80000000
  | .brandString0 => 0x80000002
  | .brandString1 => 0x80000003
  | .brandString2 => 0x80000004
  | .amdFeatures => 0x80000001
  | .amdL1CacheInfo => 0x80000005
  | .amdCacheInfo => 0x80000006
  | .amdAddressWidth => 0x80000008
  | .amdDeterministicCache => 0x8000001D

def name : PageId → String
  | .maximumBasic => "CPUID.0H"
  | .versionInfo => "CPUID.1H"
  | .legacyCacheDescriptors => "CPUID.2H"
  | .deterministicCache => "CPUID.4H"
  | .structuredFeatures => "CPUID.7H"
  | .topology => "CPUID.BH/1FH"
  | .xsave => "CPUID.DH"
  | .platformQuality => "CPUID.FH"
  | .processorTrace => "CPUID.14H"
  | .timing => "CPUID.15H"
  | .processorFrequency => "CPUID.16H"
  | .deterministicAddressTranslation => "CPUID.18H"
  | .extendedMaximum => "CPUID.80000000H"
  | .brandString0 => "CPUID.80000002H"
  | .brandString1 => "CPUID.80000003H"
  | .brandString2 => "CPUID.80000004H"
  | .amdFeatures => "CPUID.80000001H"
  | .amdL1CacheInfo => "CPUID.80000005H"
  | .amdCacheInfo => "CPUID.80000006H"
  | .amdAddressWidth => "CPUID.80000008H"
  | .amdDeterministicCache => "CPUID.8000001DH"

def ofQuery (q : CPUIDQuery) : Option PageId :=
  match q.leaf.toNat with
  | 0 => some .maximumBasic
  | 1 => some .versionInfo
  | 2 => some .legacyCacheDescriptors
  | 4 => some .deterministicCache
  | 7 => some .structuredFeatures
  | 0xB => some .topology
  | 0xD => some .xsave
  | 0xF => some .platformQuality
  | 0x14 => some .processorTrace
  | 0x15 => some .timing
  | 0x16 => some .processorFrequency
  | 0x18 => some .deterministicAddressTranslation
  | 0x80000000 => some .extendedMaximum
  | 0x80000001 => some .amdFeatures
  | 0x80000002 => some .brandString0
  | 0x80000003 => some .brandString1
  | 0x80000004 => some .brandString2
  | 0x80000005 => some .amdL1CacheInfo
  | 0x80000006 => some .amdCacheInfo
  | 0x80000008 => some .amdAddressWidth
  | 0x8000001D => some .amdDeterministicCache
  | _ => none

end PageId

structure RawPage where
  query : CPUIDQuery
  words : CPUIDWords
  deriving DecidableEq, Repr

inductive TypedPage where
  | leaf0 (page : Leaf0Page)
  | leaf1 (page : Leaf1Page)
  | cache (page : DeterministicCachePage)
  | features (page : StructuredFeaturesPage)
  | topology (page : TopologyPage)
  | xsave (page : XSavePage)
  | timing (page : TimingPage)
  | frequency (page : ProcessorFrequencyPage)
  | brand (page : BrandChunk)
  | legacyCache (page : LegacyCacheDescriptorsPage)
  | amdFeatures (page : AmdFeaturesPage)
  | amdCacheInfo (page : AmdCacheInfoPage)
  | amdAddressWidth (page : AmdAddressWidthPage)
  | raw (page : RawPage)
  deriving DecidableEq, Repr

/-- Decode only page families for which this module has a named view.  The
subleaf remains in the raw fallback, and is never silently discarded. -/
def decode (q : CPUIDQuery) (w : CPUIDWords) : TypedPage :=
  if q.leaf = 0 then .leaf0 (WordCodec.decode w)
  else if q.leaf = 1 then .leaf1 (WordCodec.decode w)
  else if q.leaf = 2 then .legacyCache (WordCodec.decode w)
  else if q.leaf = 4 || q.leaf = 0x8000001D then .cache (WordCodec.decode w)
  else if q.leaf = 7 then .features (WordCodec.decode w)
  else if q.leaf = 0xB || q.leaf = 0x1F then .topology (WordCodec.decode w)
  else if q.leaf = 0xD then .xsave (WordCodec.decode w)
  else if q.leaf = 0x15 then .timing (WordCodec.decode w)
  else if q.leaf = 0x16 then .frequency (WordCodec.decode w)
  else if q.leaf = 0x80000002 || q.leaf = 0x80000003 || q.leaf = 0x80000004 then
    .brand (WordCodec.decode w)
  else if q.leaf = 0x80000001 then .amdFeatures (WordCodec.decode w)
  else if q.leaf = 0x80000005 || q.leaf = 0x80000006 then .amdCacheInfo (WordCodec.decode w)
  else if q.leaf = 0x80000008 then .amdAddressWidth (WordCodec.decode w)
  else .raw ⟨q, w⟩

end Silmaril.X86.CPUID.Pages
