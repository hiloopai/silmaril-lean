module

public import Silmaril.X86.CPUID.Defs

/-!
# Word-sized CPUID helpers

This file keeps the fixed-width operations used by the page codecs close to the
architectural words.  The operations are intentionally defined through the
existing `BitVec` API: the fixed-width wrappers are conveniences, not a second
bit-level model.
-/

@[expose] public section

namespace Silmaril.X86.CPUID.Pages

/-- A fixed-width word with an explicit bit width. -/
structure BitSet (width : Nat) where
  value : BitVec width
  deriving DecidableEq, Repr

namespace BitSet

instance (width : Nat) : Inhabited (BitSet width) := ⟨⟨0⟩⟩

@[simp] theorem eta {width : Nat} (x : BitSet width) : BitSet.mk x.value = x := by cases x; rfl

def ofNat (width : Nat) (n : Nat) : BitSet width := ⟨BitVec.ofNat width n⟩
def toNat {width : Nat} (x : BitSet width) : Nat := x.value.toNat

def bit {width : Nat} (x : BitSet width) (index : Nat) : Bool := Nat.testBit x.toNat index

def slice {width : Nat} (x : BitSet width) (lo size : Nat) : BitVec size :=
  x.value.extractLsb' lo size

def sliceBits {width : Nat} (x : BitSet width) (lo size : Nat) : BitSet size :=
  ⟨x.slice lo size⟩

def and {width : Nat} (x y : BitSet width) : BitSet width := ⟨x.value &&& y.value⟩
def or {width : Nat} (x y : BitSet width) : BitSet width := ⟨x.value ||| y.value⟩
def xor {width : Nat} (x y : BitSet width) : BitSet width := ⟨x.value ^^^ y.value⟩
def not {width : Nat} (x : BitSet width) : BitSet width := ⟨~~~x.value⟩
def shiftLeft {width : Nat} (x : BitSet width) (n : Nat) : BitSet width := ⟨x.value <<< n⟩
def shiftRight {width : Nat} (x : BitSet width) (n : Nat) : BitSet width := ⟨x.value >>> n⟩

def updateSlice {width : Nat} (x : BitSet width) (lo size : Nat) (v : BitVec size) : BitSet width :=
  ⟨(x.value &&& ~~~((BitVec.ofNat width (2 ^ size - 1)) <<< lo)) |||
    ((v.setWidth width) <<< lo)⟩

theorem slice_eq_bitvec {width : Nat} (x : BitSet width) (lo size : Nat) :
    x.slice lo size = x.value.extractLsb' lo size := rfl

theorem and_eq_bitvec {width : Nat} (x y : BitSet width) : (x.and y).value = x.value &&& y.value := rfl
theorem or_eq_bitvec {width : Nat} (x y : BitSet width) : (x.or y).value = x.value ||| y.value := rfl
theorem xor_eq_bitvec {width : Nat} (x y : BitSet width) : (x.xor y).value = x.value ^^^ y.value := rfl

theorem updateSlice_eq_bitvec {width : Nat} (x : BitSet width) (lo size : Nat) (v : BitVec size) :
    (x.updateSlice lo size v).value =
      (x.value &&& ~~~((BitVec.ofNat width (2 ^ size - 1)) <<< lo)) |||
        ((v.setWidth width) <<< lo) := rfl

end BitSet

/-- A declaration macro for named architectural bitsets. -/
syntax "bitset_decl " ident " : " term : command
macro_rules
  | `(bitset_decl $name:ident : $width:term) => `(abbrev $name := BitSet $width)

bitset_decl Word8 : 8
bitset_decl Word16 : 16
bitset_decl Word32 : 32
bitset_decl Word64 : 64

namespace UInt32

/-- The lossless bridge from a machine `UInt32` to a 32-bit bitset. -/
def toBitSet (x : UInt32) : Word32 := ⟨x.toBitVec⟩
def ofBitSet (x : Word32) : UInt32 := UInt32.ofBitVec x.value

@[simp] theorem of_toBitSet (x : UInt32) : ofBitSet (toBitSet x) = x := by
  simp [toBitSet, ofBitSet]

@[simp] theorem to_ofBitSet (x : Word32) : toBitSet (ofBitSet x) = x := by
  cases x
  simp [toBitSet, ofBitSet]

end UInt32

namespace UInt64

def toBitSet (x : UInt64) : Word64 := ⟨x.toBitVec⟩
def ofBitSet (x : Word64) : UInt64 := UInt64.ofBitVec x.value

@[simp] theorem of_toBitSet (x : UInt64) : ofBitSet (toBitSet x) = x := by
  simp [toBitSet, ofBitSet]

@[simp] theorem to_ofBitSet (x : Word64) : toBitSet (ofBitSet x) = x := by
  cases x
  simp [toBitSet, ofBitSet]

end UInt64

namespace UInt8

def toBitSet (x : UInt8) : Word8 := ⟨x.toBitVec⟩
def ofBitSet (x : Word8) : UInt8 := UInt8.ofBitVec x.value

@[simp] theorem of_toBitSet (x : UInt8) : ofBitSet (toBitSet x) = x := by
  simp [toBitSet, ofBitSet]

end UInt8

/-- The usual little-endian slice of a word. -/
def lowByte (x : UInt32) : UInt8 := UInt8.ofNat (x.toNat % 256)
def byte1 (x : UInt32) : UInt8 := UInt8.ofNat ((x.toNat / 256) % 256)
def byte2 (x : UInt32) : UInt8 := UInt8.ofNat ((x.toNat / 65536) % 256)
def byte3 (x : UInt32) : UInt8 := UInt8.ofNat ((x.toNat / 16777216) % 256)

def packUInt32LE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)

theorem packUInt32LE_lowByte (b0 b1 b2 b3 : UInt8) :
    lowByte (packUInt32LE b0 b1 b2 b3) = b0 := by
  apply UInt8.toNat_inj.mp
  simp [lowByte, packUInt32LE, UInt32.toNat_ofNat]
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  omega

theorem packUInt32LE_byte1 (b0 b1 b2 b3 : UInt8) :
    byte1 (packUInt32LE b0 b1 b2 b3) = b1 := by
  apply UInt8.toNat_inj.mp
  simp [byte1, packUInt32LE, UInt32.toNat_ofNat]
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  omega

theorem packUInt32LE_byte2 (b0 b1 b2 b3 : UInt8) :
    byte2 (packUInt32LE b0 b1 b2 b3) = b2 := by
  apply UInt8.toNat_inj.mp
  simp [byte2, packUInt32LE, UInt32.toNat_ofNat]
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  omega

theorem packUInt32LE_byte3 (b0 b1 b2 b3 : UInt8) :
    byte3 (packUInt32LE b0 b1 b2 b3) = b3 := by
  apply UInt8.toNat_inj.mp
  simp [byte3, packUInt32LE, UInt32.toNat_ofNat]
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  omega

@[simp] theorem packUInt32LE_bytes (x : UInt32) :
    packUInt32LE (lowByte x) (byte1 x) (byte2 x) (byte3 x) = x := by
  apply UInt32.toNat_inj.mp
  simp [packUInt32LE, lowByte, byte1, byte2, byte3, UInt32.toNat_ofNat]
  have h := x.toNat_lt
  omega

/-- Typed values for common architectural fields. -/
def fieldValue (x : Word32) (lo width : Nat) : Word32 :=
  ⟨BitVec.ofNat 32 (x.value.extractLsb' lo width).toNat⟩

theorem fieldValue_eq_slice (x : Word32) (lo width : Nat) :
    (fieldValue x lo width).value =
      BitVec.ofNat 32 (x.value.extractLsb' lo width).toNat := rfl

end Silmaril.X86.CPUID.Pages
