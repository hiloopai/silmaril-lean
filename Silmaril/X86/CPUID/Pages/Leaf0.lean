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

def nthByte (s : String) (n : Nat) : UInt8 :=
  if h : n < s.toUTF8.size then s.toUTF8[n]'h else 0

/-- Construct a payload from a string literal.  The default proof checks its
length while elaborating the literal; arbitrary non-ASCII bytes remain possible
through the structure constructor. -/
def ofString! (s : String) (h : s.toUTF8.size = 12 := by decide) : Payload12 :=
  if _h : s.toUTF8.size = 12 then
    ⟨nthByte s 0, nthByte s 1, nthByte s 2, nthByte s 3,
      nthByte s 4, nthByte s 5, nthByte s 6, nthByte s 7,
      nthByte s 8, nthByte s 9, nthByte s 10, nthByte s 11⟩
  else
    False.elim (_h h)

syntax "cpuid_string! " str : term
macro_rules
  | `(cpuid_string! $s:str) => `(Payload12.ofString! $s)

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
  simp [pack, unpack, packUInt32LE_lowByte, packUInt32LE_byte1,
    packUInt32LE_byte2, packUInt32LE_byte3]

@[simp] theorem pack_unpack (v : CPUID.VendorTriple) : pack (unpack v) = v := by
  cases v
  simp [pack, unpack, packUInt32LE_bytes]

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
  cases x with
  | mk maximum vendor =>
    simp only [toWords, ofWords]
    congr
    exact Payload12.unpack_pack vendor

@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := by
  cases w
  simp [toWords, ofWords]

@[simp] theorem ofLeaf0_toLeaf0 (x : Leaf0Page) : ofLeaf0 (toLeaf0 x) = x := by
  cases x with
  | mk maximum vendor =>
    simp only [toLeaf0, ofLeaf0]
    congr
    exact Payload12.unpack_pack vendor

@[simp] theorem toLeaf0_ofLeaf0 (x : CPUID.Leaf0) : toLeaf0 (ofLeaf0 x) = x := by
  cases x
  simp [toLeaf0, ofLeaf0]

end Leaf0Page

end Silmaril.X86.CPUID.Pages
