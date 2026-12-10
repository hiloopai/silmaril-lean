module

public import Silmaril.X86.CPUID.Pages.Word

/-!
# CPUID leaf 0: maximum leaf and vendor payload

The vendor field is deliberately modeled as twelve bytes rather than as an
ASCII-only value.  The well-known vendor names are conveniences layered on top
of this lossless payload.
-/

@[expose] public section

namespace Silmaril.X86.CPUID.Pages

/-- A lossless twelve-byte CPUID payload. -/
structure Payload12 where
  b0 : UInt8
  b1 : UInt8
  b2 : UInt8
  b3 : UInt8
  b4 : UInt8
  b5 : UInt8
  b6 : UInt8
  b7 : UInt8
  b8 : UInt8
  b9 : UInt8
  b10 : UInt8
  b11 : UInt8
  deriving DecidableEq, Repr

namespace Payload12

def toList (p : Payload12) : List UInt8 :=
  [p.b0, p.b1, p.b2, p.b3, p.b4, p.b5, p.b6, p.b7, p.b8, p.b9, p.b10, p.b11]

/-- UTF-8 bytes in wire order. The premise makes every index total. -/
def ofString! (s : String) (h : s.toUTF8.size = 12 := by decide) : Payload12 :=
  let bytes := s.toUTF8
  have bound : bytes.size = 12 := h
  ⟨bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5],
    bytes[6], bytes[7], bytes[8], bytes[9], bytes[10], bytes[11]⟩

/-- Check the decoded literal at expansion time, then discharge the independent
    byte-array length obligation when elaborating the constructor. -/
macro "cpuid_string! " s:str : term => do
  unless s.getString.utf8ByteSize == 12 do
    Lean.Macro.throwErrorAt s "expected exactly 12 UTF-8 bytes"
  `(Payload12.ofString! $s)

def pack (p : Payload12) : CPUID.VendorTriple :=
  ⟨packUInt32LE p.b0 p.b1 p.b2 p.b3,
    packUInt32LE p.b4 p.b5 p.b6 p.b7,
    packUInt32LE p.b8 p.b9 p.b10 p.b11⟩

def unpack (v : CPUID.VendorTriple) : Payload12 :=
  ⟨lowByte v.ebx, byte1 v.ebx, byte2 v.ebx, byte3 v.ebx,
    lowByte v.edx, byte1 v.edx, byte2 v.edx, byte3 v.edx,
    lowByte v.ecx, byte1 v.ecx, byte2 v.ecx, byte3 v.ecx⟩

@[simp] theorem unpack_pack (p : Payload12) : unpack (pack p) = p := by
  cases p
  simp [pack, unpack]

@[simp] theorem pack_unpack (v : CPUID.VendorTriple) : pack (unpack v) = v := by
  cases v
  simp [pack, unpack]

/-- The vendor values traditionally shown by CPUID tooling. -/
def genuineIntel : Payload12 := cpuid_string! "GenuineIntel"
def authenticAMD : Payload12 := cpuid_string! "AuthenticAMD"
def centaurHauls : Payload12 := cpuid_string! "CentaurHauls"

@[simp] theorem genuineIntel_pack : pack genuineIntel = CPUID.VendorTriple.genuineIntel := by
  rfl

@[simp] theorem authenticAMD_pack : pack authenticAMD = CPUID.VendorTriple.authenticAMD := by
  rfl

@[simp] theorem centaurHauls_pack : pack centaurHauls = CPUID.VendorTriple.centaurHauls := by
  rfl

end Payload12

/-- A typed, lossless view of leaf 0. -/
structure Leaf0Page where
  maximum : UInt32
  vendor : Payload12
  deriving DecidableEq, Repr

namespace Leaf0Page

def toWords (x : Leaf0Page) : CPUIDWords :=
  ⟨x.maximum, (x.vendor.pack).ebx, (x.vendor.pack).ecx, (x.vendor.pack).edx⟩

def ofWords (w : CPUIDWords) : Leaf0Page :=
  ⟨w.eax, Payload12.unpack ⟨w.ebx, w.edx, w.ecx⟩⟩

def toLeaf0 (x : Leaf0Page) : CPUID.Leaf0 :=
  ⟨x.maximum, x.vendor.pack⟩

def ofLeaf0 (x : CPUID.Leaf0) : Leaf0Page :=
  ⟨x.maximum, Payload12.unpack x.vendor⟩

@[simp] theorem of_to (x : Leaf0Page) : ofWords (toWords x) = x := by
  exact congrArg (Leaf0Page.mk x.maximum) (Payload12.unpack_pack x.vendor)

@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := by
  cases w
  simp [toWords, ofWords]

@[simp] theorem ofLeaf0_toLeaf0 (x : Leaf0Page) : ofLeaf0 (toLeaf0 x) = x := by
  exact congrArg (Leaf0Page.mk x.maximum) (Payload12.unpack_pack x.vendor)

@[simp] theorem toLeaf0_ofLeaf0 (x : CPUID.Leaf0) : toLeaf0 (ofLeaf0 x) = x := by
  cases x
  simp [toLeaf0, ofLeaf0]

end Leaf0Page

end Silmaril.X86.CPUID.Pages
