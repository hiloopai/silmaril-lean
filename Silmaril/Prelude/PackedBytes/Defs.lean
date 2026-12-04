module

public import Silmaril.Prelude.PackedNat.Bytes.Thms
public import Init.Data.ByteArray.Basic

/-! # Checked fixed-length packed byte arrays

`PackedBytes n` is the little-endian value of exactly `n` bytes.  Its only payload is the
existing `PackedNat (8 * n)`, so bitwise operations and arithmetic slices use the `Nat` kernel
operations already audited for `PackedNat`.  The checked constructors retain the distinction
between a value that fits and a value that would lose high bits.
-/

@[expose] public section

namespace Silmaril

/-- A verified little-endian array of exactly `n` bytes. -/
structure PackedBytes (n : Nat) where
  /-- The packed low-byte-first representation. -/
  toPacked : PackedNat (8 * n)
  deriving DecidableEq

namespace PackedBytes

variable {n : Nat}

/-- A byte array whose length is carried as a proposition. -/
def SizedByteArray (n : Nat) := { bytes : ByteArray // bytes.data.toList.length = n }

/-- A dynamically sized packed byte array. -/
structure Dynamic where
  length : Nat
  bytes : PackedBytes length

@[inline] def zero : PackedBytes n := ⟨0⟩

instance : Inhabited (PackedBytes n) := ⟨zero⟩

instance : Zero (PackedBytes n) := ⟨zero⟩

/-- The raw number, for arithmetic and bitwise callers. -/
@[inline] def val (x : PackedBytes n) : Nat := x.toPacked.val

/-- The fixed number of bytes, least significant byte first. -/
@[inline] def toList (x : PackedBytes n) : List UInt8 := x.toPacked.toListLE

/-- The fixed number of bytes as a native byte array. -/
@[inline] def toByteArray (x : PackedBytes n) : ByteArray := ⟨⟨x.toList⟩⟩

/-- The fixed-size byte-array view. -/
def toSizedByteArray (x : PackedBytes n) : SizedByteArray n :=
  ⟨x.toByteArray, by
    change x.toPacked.toListLE.length = n
    rw [PackedNat.length_toListLE]
    omega⟩

/-! The total inverse on a size-certified byte array uses the same little-endian
    value as the checked list constructor. -/

def ofSizedByteArray (b : SizedByteArray n) : PackedBytes n :=
  ⟨⟨KBytes.leVal b.1.data.toList, by
    apply PackedNat.leVal_lt_of_length_le
    simp [b.2]⟩⟩

@[inline] def Dynamic.toByteArray (x : Dynamic) : ByteArray := x.bytes.toByteArray

/-- Pack a native byte array at its exact dynamic length. -/
def Dynamic.ofByteArray (b : ByteArray) : Dynamic :=
  let xs := b.data.toList
  ⟨xs.length, ⟨KBytes.leVal xs, by
    apply PackedNat.leVal_lt_of_length_le
    omega⟩⟩

/-- Checked construction from a raw number.  A number with any high bit is rejected. -/
def ofNat? (v : Nat) : Option (PackedBytes n) :=
  (PackedNat.ofNat? v).map (fun p => ⟨p⟩)

/-- Checked construction from a list.  Short lists are padded with high zero bytes. -/
def ofList? (bs : List UInt8) : Option (PackedBytes n) :=
  (PackedNat.ofListLE? bs).map (fun p => ⟨p⟩)

/-- Checked dynamic construction whose result width is the input list length. -/
def ofListDynamic? (bs : List UInt8) : Option (PackedBytes bs.length) :=
  ofList? bs

/-- Checked construction from a list of exactly `n` bytes. -/
def ofListExact? (bs : List UInt8) : Option (PackedBytes n) :=
  if _h : bs.length = n then ofList? bs else none

/-- Checked construction from a fixed-size byte array. -/
def ofSizedByteArray? (b : SizedByteArray n) : Option (PackedBytes n) :=
  ofListExact? b.1.data.toList

/-- Checked construction from a native byte array of exactly `n` bytes. -/
def ofByteArray? (bs : ByteArray) : Option (PackedBytes n) :=
  ofListExact? bs.data.toList

/-- The byte at an untrusted index, or `none` when it is outside the fixed length. -/
def get? (x : PackedBytes n) (i : Nat) : Option UInt8 :=
  if _h : i < n then some (x.toPacked.getByte i) else none

/-- The byte at a checked index. -/
def get (x : PackedBytes n) (i : Fin n) : UInt8 := x.toPacked.getByte i.val

/-- A checked arithmetic slice.  It reads by shift and mask and does not flatten the array. -/
def slice? (x : PackedBytes n) (offset length : Nat) : Option (PackedBytes length) :=
  if _h : offset + length ≤ n then
    some ⟨x.toPacked.getSlice (8 * offset) (8 * length)⟩
  else none

/-- A slice with a statically supplied range proof. -/
def slice (x : PackedBytes n) (offset length : Nat) (_h : offset + length ≤ n) : PackedBytes length :=
  ⟨x.toPacked.getSlice (8 * offset) (8 * length)⟩

/-- Join two arrays without flattening. -/
def join {m : Nat} (x : PackedBytes n) (y : PackedBytes m) : PackedBytes (n + m) :=
  ⟨⟨(PackedNat.join x.toPacked y.toPacked).val, by
      rw [Nat.mul_add]
      exact (PackedNat.join x.toPacked y.toPacked).isLt⟩⟩

/-! ## Bitwise operations -/

@[inline] def and (x y : PackedBytes n) : PackedBytes n := ⟨x.toPacked &&& y.toPacked⟩

@[inline] def or (x y : PackedBytes n) : PackedBytes n := ⟨x.toPacked ||| y.toPacked⟩

@[inline] def xor (x y : PackedBytes n) : PackedBytes n := ⟨x.toPacked ^^^ y.toPacked⟩

@[inline] def not (x : PackedBytes n) : PackedBytes n := ⟨~~~x.toPacked⟩

instance : AndOp (PackedBytes n) := ⟨and⟩
instance : OrOp (PackedBytes n) := ⟨or⟩
instance : XorOp (PackedBytes n) := ⟨xor⟩
instance : Complement (PackedBytes n) := ⟨not⟩

/-! ## Independent decoders used by the refinement laws and benchmark -/

/-- Decode low bytes by repeatedly shifting eight bits and masking one byte. -/
def decodeRolling : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, v => UInt8.ofNat (PackedNat.slice v 0 8) :: decodeRolling k (Nat.shiftRight v 8)

/-- Decode `chunks` groups of `chunk` bytes with a mask and a whole-chunk shift. -/
def decodeChunked (chunk : Nat) : Nat → Nat → List UInt8
  | 0, _ => []
  | chunks + 1, v =>
      decodeRolling chunk (PackedNat.slice v 0 (8 * chunk)) ++
        decodeChunked chunk chunks (Nat.shiftRight v (8 * chunk))

end PackedBytes

end Silmaril
