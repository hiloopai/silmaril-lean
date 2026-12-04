module

public import Init.Data.BitVec.Basic
public import Init.Data.ByteArray.Basic
public import Silmaril.Prelude.Span.Defs
public import Silmaril.Prelude.Bytes.Digits.Defs

/-! # Native fixed-width bit and byte strings

`ByteVec n` is Lean's native `BitVec (n * 8)`. `PackedBits` and `PackedBytes` retain their
runtime width in a dependent tag. Byte offsets are little-endian, so byte zero contains the
least significant eight bits.
-/

@[expose] public section

namespace Silmaril

/-- A fixed-width byte string represented by the native bit vector. -/
abbrev ByteVec (n : Nat) := BitVec (n * 8)

/-- A bit string with its width carried by the value. -/
abbrev PackedBits := Sigma BitVec

/-- A byte string with its byte width carried by the value. -/
abbrev PackedBytes := Sigma ByteVec

namespace BitVec

/-- Wrap a natural number at the requested width. -/
def ofNatWrap (width value : Nat) : BitVec width := BitVec.ofNat width value

/-- Check a natural number against the exact native bit-vector bound. -/
def ofNat? (width value : Nat) : Option (BitVec width) :=
  if h : value < 2 ^ width then some (BitVec.ofNatLT value h) else none

/-- A width cast that preserves the native payload. -/
def castWidth {n m : Nat} (h : n = m) (x : BitVec n) : BitVec m := BitVec.cast h x

/-- The little-endian concatenation of two bit vectors. The first operand occupies low bits. -/
def join {lo hi : Nat} (low : BitVec lo) (high : BitVec hi) : BitVec (lo + hi) :=
  BitVec.cast (Nat.add_comm hi lo) (BitVec.append high low)

/-- A checked bit slice using a relative span measured in bits. -/
def slice? {n : Nat} (x : BitVec n) (span : Span.Relative) : Option (BitVec span.length) :=
  if _h : span.Fits n then some (BitVec.extractLsb' span.offset span.length x) else none

/-- A proof-taking bit slice using a relative span measured in bits. -/
def slice {n : Nat} (x : BitVec n) (span : Span.Relative) (_h : span.Fits n) : BitVec span.length :=
  BitVec.extractLsb' span.offset span.length x

/-- Package a width-indexed bit vector. -/
def pack {n : Nat} (x : BitVec n) : PackedBits := ⟨n, x⟩

end BitVec

namespace ByteVec

/-- Construct a byte vector by wrapping its payload modulo `2 ^ (8 * n)`. -/
def ofNatWrap (n value : Nat) : ByteVec n := BitVec.ofNat (n * 8) value

/-- Build a byte vector from a natural below its exact bound. -/
def ofNatLT {n : Nat} (value : Nat) (h : value < 2 ^ (n * 8)) : ByteVec n :=
  BitVec.ofNatLT value h

/-- Check a natural number against the exact byte-vector bound. -/
def ofNat? (n value : Nat) : Option (ByteVec n) :=
  if h : value < 2 ^ (n * 8) then some (BitVec.ofNatLT value h) else none

/-- A named byte-vector width cast that preserves the native payload. -/
def castWidth {n m : Nat} (h : n = m) (x : ByteVec n) : ByteVec m :=
  BitVec.cast (by simpa [ByteVec] using congrArg (· * 8) h) x

/-- The little-endian concatenation of byte vectors. The first operand occupies low bytes. -/
def join {lo hi : Nat} (low : ByteVec lo) (high : ByteVec hi) : ByteVec (lo + hi) :=
  BitVec.cast (Nat.add_mul lo hi 8).symm (BitVec.join low high)

/-- Byte `i`, with byte zero at the low end. -/
def getByte {n : Nat} (x : ByteVec n) (i : Fin n) : UInt8 :=
  UInt8.ofBitVec (BitVec.extractLsb' (8 * i.val) 8 x)

/-- Checked byte lookup. -/
def getByte? {n : Nat} (x : ByteVec n) (i : Nat) : Option UInt8 :=
  if h : i < n then some (getByte x ⟨i, h⟩) else none

/-- A proof-taking byte slice using a relative span measured in bytes. -/
def slice {n : Nat} (x : ByteVec n) (span : Span.Relative) (_h : span.Fits n) : ByteVec span.length :=
  BitVec.cast (Nat.mul_comm 8 span.length)
    (BitVec.extractLsb' (8 * span.offset) (8 * span.length) x)

/-- A checked byte slice using a relative span measured in bytes. -/
def slice? {n : Nat} (x : ByteVec n) (span : Span.Relative) : Option (ByteVec span.length) :=
  if h : span.Fits n then some (slice x span h) else none

/-- The little-endian bytes of a byte vector. -/
def toListLE {n : Nat} (x : ByteVec n) : List UInt8 :=
  KBytes.unpack n x.toNat

/-- The little-endian bytes as a byte array. -/
def toByteArray {n : Nat} (x : ByteVec n) : ByteArray :=
  ⟨⟨toListLE x⟩⟩

/-- Build a byte vector from an exact little-endian byte list. -/
def ofListLE {n : Nat} (bs : List UInt8) (_h : bs.length = n) : ByteVec n :=
  BitVec.ofNat (n * 8) (KBytes.leVal bs)

/-- Checked little-endian byte-list conversion. -/
def ofListLE? (n : Nat) (bs : List UInt8) : Option (ByteVec n) :=
  if h : bs.length = n then some (ofListLE bs h) else none

/-- Build a byte vector from an exactly sized byte array. -/
def ofByteArray (n : Nat) (bytes : ByteArray) (_h : bytes.size = n) : ByteVec n :=
  ofListLE bytes.data.toList (by
    rw [Array.length_toList, ByteArray.size_data, _h])

/-- Checked byte-array conversion with an explicit exact-size result. -/
def ofByteArray? (n : Nat) (bytes : ByteArray) : Option (ByteVec n) :=
  if h : bytes.size = n then some (ofByteArray n bytes h) else none

/-- Package a width-indexed byte vector. -/
def pack {n : Nat} (x : ByteVec n) : PackedBytes := ⟨n, x⟩

end ByteVec

namespace PackedBits

/-- The payload's width in bits. -/
def width (x : PackedBits) : Nat := x.1

/-- The native payload. -/
def value (x : PackedBits) : BitVec x.1 := x.2

/-- The natural payload. -/
def toNat (x : PackedBits) : Nat := x.2.toNat

end PackedBits

namespace PackedBytes

/-- Pack a bit vector as bytes only when its width is byte-aligned. -/
def ofBits? {width : Nat} (x : BitVec width) : Option PackedBytes :=
  if h : width % 8 = 0 then
    some ⟨width / 8, BitVec.cast (by omega) x⟩
  else none

/-- View a packed byte string at its exact bit width. -/
def toBits (x : PackedBytes) : BitVec (x.1 * 8) := x.2

/-- The payload's width in bytes. -/
def byteLength (x : PackedBytes) : Nat := x.1

/-- The native payload. -/
def value (x : PackedBytes) : ByteVec x.1 := x.2

/-- The natural payload. -/
def toNat (x : PackedBytes) : Nat := x.2.toNat

/-- The exact little-endian byte list. -/
def toListLE (x : PackedBytes) : List UInt8 := x.2.toListLE

end PackedBytes

end Silmaril
