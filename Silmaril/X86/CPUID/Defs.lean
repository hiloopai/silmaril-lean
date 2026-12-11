module

public import Silmaril.X86.Basic
public import Silmaril.X86.Ext.Wire.Semantics

/-!
# Abstract CPUID data

This header contains the architecture-independent CPUID values and the raw oracle.  Register
views and codec laws live in `Silmaril.X86.CPUID.Codec`; implementation predicates live in
`Silmaril.X86.CPUID.Specs`.  Keeping those layers separate makes the words usable by both the
wire model and higher-level feature specifications.
-/

@[expose] public section

namespace Silmaril.X86.CPUID

/-- Four canonical word-sized CPUID outputs in their architectural order. -/
structure CPUIDWords where
  eax : UInt32
  ebx : UInt32
  ecx : UInt32
  edx : UInt32
  deriving DecidableEq, Repr

/-- Concatenate two output words, with the first in bits 0–31. -/
def CPUIDWords.join64 (lo hi : UInt32) : UInt64 :=
  (hi.toUInt64 <<< 32) ||| lo.toUInt64

/-- Position in a CPUID observation, shared by layouts and constraints. -/
inductive OutputWord where
  | eax | ebx | ecx | edx
  deriving DecidableEq, Repr

def OutputWord.get (r : OutputWord) (w : CPUIDWords) : UInt32 :=
  match r with
  | .eax => w.eax
  | .ebx => w.ebx
  | .ecx => w.ecx
  | .edx => w.edx

/-- A CPUID input leaf. Unknown values remain representable rather than being rejected. -/
structure CPUIDLeaf where
  value : UInt32
  deriving DecidableEq, Repr

namespace CPUIDLeaf

def zero : CPUIDLeaf := ⟨0⟩
def one : CPUIDLeaf := ⟨1⟩
def extendedMaximum : CPUIDLeaf := ⟨0x80000000⟩
end CPUIDLeaf

/-- Leaf 0's raw 12-byte vendor payload, in EBX/EDX/ECX order. -/
structure VendorTriple where
  ebx : UInt32
  edx : UInt32
  ecx : UInt32
  deriving DecidableEq, Repr

namespace VendorTriple

def genuineIntel : VendorTriple := ⟨0x756e6547, 0x49656e69, 0x6c65746e⟩
def authenticAMD : VendorTriple := ⟨0x68747541, 0x69746e65, 0x444d4163⟩
def centaurHauls : VendorTriple := ⟨0x746e6543, 0x48727561, 0x736c7561⟩

def toWords (v : VendorTriple) : CPUIDWords := ⟨0, v.ebx, v.ecx, v.edx⟩
def ofWords (w : CPUIDWords) : VendorTriple := ⟨w.ebx, w.edx, w.ecx⟩

@[simp] theorem of_to (v : VendorTriple) : ofWords (toWords v) = v := by cases v; rfl
@[simp] theorem to_of (w : CPUIDWords) (h : w.eax = 0) : toWords (ofWords w) = w := by
  cases w with
  | mk eax ebx ecx edx => simp_all [toWords, ofWords]
end VendorTriple

/-- The complete raw leaf-0 result. The maximum leaf is separate from the vendor
interpretation, so vendor interpretation cannot erase EAX. -/
structure Leaf0 where
  maximum : UInt32
  vendor : VendorTriple
  deriving DecidableEq, Repr

namespace Leaf0

def toWords (x : Leaf0) : CPUIDWords :=
  ⟨x.maximum, x.vendor.ebx, x.vendor.ecx, x.vendor.edx⟩
def ofWords (w : CPUIDWords) : Leaf0 :=
  ⟨w.eax, ⟨w.ebx, w.edx, w.ecx⟩⟩
@[simp] theorem of_to (x : Leaf0) : ofWords (toWords x) = x := by cases x; rfl
@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := by cases w; rfl
end Leaf0

/-- The uninterpreted raw four-word result of leaf 1. -/
structure Leaf1 where
  eax : UInt32
  ebx : UInt32
  ecx : UInt32
  edx : UInt32
  deriving DecidableEq, Repr

namespace Leaf1

/-- Raw feature bits; interpretation is a separate named API. -/
def bit (x : UInt32) (n : Nat) : Bool := Nat.testBit x.toNat n

def stepping (x : Leaf1) : UInt32 := UInt32.ofNat (x.eax.toNat % 16)
def model (x : Leaf1) : UInt32 := UInt32.ofNat ((x.eax.toNat / 16) % 16)
def family (x : Leaf1) : UInt32 := UInt32.ofNat ((x.eax.toNat / 256) % 16)
def hasFpu (x : Leaf1) : Bool := bit x.edx 0
def hasVme (x : Leaf1) : Bool := bit x.edx 1
def hasApic (x : Leaf1) : Bool := bit x.edx 9
def hasSse (x : Leaf1) : Bool := bit x.edx 25
def hasSse2 (x : Leaf1) : Bool := bit x.edx 26
def hasSse3 (x : Leaf1) : Bool := bit x.ecx 0
def hasAvx (x : Leaf1) : Bool := bit x.ecx 28

def toWords (x : Leaf1) : CPUIDWords := ⟨x.eax, x.ebx, x.ecx, x.edx⟩
def ofWords (w : CPUIDWords) : Leaf1 := ⟨w.eax, w.ebx, w.ecx, w.edx⟩
@[simp] theorem of_to (x : Leaf1) : ofWords (toWords x) = x := by cases x; rfl
@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := by cases w; rfl
end Leaf1

/-- Conversion to the existing lossless wire reply type. -/
def CPUIDWords.toReply (w : CPUIDWords) : Silmaril.X86.Ext.Wire.CpuidReply :=
  ⟨w.eax.toBitVec, w.ebx.toBitVec, w.ecx.toBitVec, w.edx.toBitVec⟩

/-- Conversion from the existing lossless wire reply type. -/
def CPUIDWords.ofReply (r : Silmaril.X86.Ext.Wire.CpuidReply) : CPUIDWords :=
  ⟨UInt32.ofBitVec r.eax, UInt32.ofBitVec r.ebx, UInt32.ofBitVec r.ecx, UInt32.ofBitVec r.edx⟩

@[simp] theorem CPUIDWords.ofReply_toReply (w : CPUIDWords) :
    CPUIDWords.ofReply w.toReply = w := by
  cases w
  simp [CPUIDWords.toReply, CPUIDWords.ofReply]

@[simp] theorem CPUIDWords.toReply_ofReply (r : Silmaril.X86.Ext.Wire.CpuidReply) :
    (CPUIDWords.ofReply r).toReply = r := by
  cases r
  simp [CPUIDWords.toReply, CPUIDWords.ofReply]

/-- A CPUID query retains both the leaf and the subleaf. -/
structure CPUIDQuery where
  leaf : UInt32
  subleaf : UInt32
  deriving DecidableEq, Repr

/-- A raw result retains arbitrary register words for every leaf and subleaf. -/
structure CPUIDResult (leaf : CPUIDLeaf) where
  words : CPUIDWords

/-- Interpreted leaf-0 data is available only for the leaf-0 query. -/
def CPUIDResult.leaf0 (r : CPUIDResult .zero) : Leaf0 := Leaf0.ofWords r.words

/-- A total, raw CPUID implementation.  Architectural side conditions are separate
predicates in `Silmaril.X86.CPUID.Specs`. -/
structure CPUIDImplementation where
  result : CPUIDQuery → CPUIDWords

/-- The register effect used by the existing byte-faithful CPUID model. -/
def cpuidResult (c : CPUIDImplementation) (leaf subleaf : BitVec 32) :
    Silmaril.X86.Ext.Wire.CpuidReply :=
  (c.result ⟨UInt32.ofBitVec leaf, UInt32.ofBitVec subleaf⟩).toReply

/-- A concrete implementation can be supplied to the existing `Platform` oracle. -/
def CPUIDImplementation.platform (c : CPUIDImplementation) :
    Silmaril.X86.Ext.Wire.Platform :=
  ⟨fun leaf subleaf => c.result ⟨UInt32.ofBitVec leaf, UInt32.ofBitVec subleaf⟩ |>.toReply⟩

end Silmaril.X86.CPUID
