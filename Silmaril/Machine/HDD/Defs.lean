module

public import Silmaril.Prelude.PackedNat.Log.Defs
public import Silmaril.Prelude.Stream.Operations.Packed.Defs
public import Silmaril.Prelude.Stream.Finite.Bytes.Defs

/-! # Read-only sparse disk images

A `Tree pageLog height` covers `2 ^ height` pages of `2 ^ pageLog` bytes each.
Each branch bisects its extent. A zero subtree takes one constructor at any height.
A data leaf stores one bounded little-endian `Nat` in the landed `PackedLog` family.
Generators can define and name those literals and the branches independently.

A `File` carries the logical byte length, which can end anywhere in the tree, including
inside a sector. Physical bytes beyond that length are ignored. Offsets are zero-based.
Sectors and aligned tiles take indices in units of their own width. A range takes a byte
offset and count. Clipped ranges stop at EOF. Padded ranges, bytes and aligned reads
supply zeros past EOF, including at offsets beyond tree capacity.

## Traversal and packing cost

A physical page lookup visits at most `height + 1` constructors. A nonempty clipped
range intersecting `k` physical pages visits at most `2 * height + 2 * k` constructors.
At each depth at most two subtrees partially overlap the interval of selected pages.
The remaining visited nodes lie in complete subtrees with at most `k` leaves total.
A zero constructor ends descent immediately and emits one zero leaf for the whole overlap.
An empty logical range returns before inspecting the root. Padding costs at most one
additional rope node and one zero leaf.

These bounds count tree visits. Sector reads also shift and truncate a packed `Nat`.
Aligned reads combine the returned rope into one `Nat` and use a mask of the requested
bit width for nonempty windows. Use ranges when the result should stay segmented.
`toList` is the dense specification and expands all represented bytes when evaluated.

## Existing byte and page APIs

`Sector` is the same `PackedLog` family used by `Machine.Page.Page.toPacked` and
`Machine.Page.Page.ofPacked`. Convert an individual sector through those functions
to use the uniform-byte page operations. `KBits.ofKBytes` views a returned byte window
in MSB-first octet order. `File.toByteStream` exposes the landed zero-tailed byte
observation interface without converting the image to a list. `File.toByteAligned`
retains the logical EOF when passing the same reader to finite stream operations.
-/

@[expose] public section

namespace Silmaril.Machine.HDD

/-- A fixed `2 ^ pageLog`-byte little-endian leaf. For example a 512-byte sector
is a `Packed4096`, and can be declared with `PackedNat.ofNatLt` and a bound proof. -/
abbrev Sector (pageLog : Nat) := PackedLog pageLog

/-- A packed sector as one well-formed byte leaf with its full length. -/
def Sector.toBytes {pageLog : Nat} (data : Sector pageLog) : KBytes :=
  .leaf (2 ^ pageLog) data.val

/-- The byte capacity of a subtree. -/
def capacity (pageLog height : Nat) : Nat := 2 ^ height * 2 ^ pageLog

/-- A complete binary page tree, with explicit sparse zero subtrees. -/
inductive Tree (pageLog : Nat) : Nat → Type where
  | zero {height : Nat} : Tree pageLog height
  | leaf (data : Sector pageLog) : Tree pageLog 0
  | branch {height : Nat} (left right : Tree pageLog height) : Tree pageLog (height + 1)

namespace Tree

variable {pageLog height : Nat}

/-- Find one physical page. Vacant positions and positions outside capacity read as zero. -/
def readPage : {height : Nat} → Tree pageLog height → Nat → Sector pageLog
  | _, .zero, _ => PackedNat.zero
  | _, .leaf data, i => if i = 0 then data else PackedNat.zero
  | h + 1, .branch l r, i =>
    if i < 2 ^ h then l.readPage i else r.readPage (i - 2 ^ h)

/-- Dense byte specification, including every physical zero and every padding byte. -/
def toList : {height : Nat} → Tree pageLog height → List UInt8
  | h, .zero => List.replicate (capacity pageLog h) 0
  | _, .leaf data => (Sector.toBytes data).toList
  | _, .branch l r => l.toList ++ r.toList

/-- A physical range clipped to the subtree capacity. Returns a `KBytes` rope whose
leaves come from intersecting sectors or zero subtrees. Each visited branch sends
only the intersecting part of the request to each child. -/
def readRange : {height : Nat} → Tree pageLog height → Nat → Nat → KBytes
  | h, .zero, off, count => .leaf (min count (capacity pageLog h - off)) 0
  | _, .leaf data, off, count =>
    (Sector.toBytes data).readClipped off count
  | h + 1, .branch l r, off, count =>
    let half := capacity pageLog h
    if count = 0 then KBytes.empty
    else if off + count ≤ half then l.readRange off count
    else if half ≤ off then r.readRange (off - half) count
    else l.readRange off (half - off) ++ r.readRange 0 (count - (half - off))

end Tree

/-- A file with an exact logical byte length and a capacity witness. -/
structure File (pageLog : Nat) where
  height : Nat
  byteLength : Nat
  root : Tree pageLog height
  fits : byteLength ≤ capacity pageLog height

namespace File

variable {pageLog : Nat}

/-- The logical bytes, in order. -/
def toList (f : File pageLog) : List UInt8 := f.root.toList.take f.byteLength

/-- Read up to `count` logical bytes. EOF and empty windows produce an empty result. -/
def readRange (f : File pageLog) (off count : Nat) : KBytes :=
  let n := min count (f.byteLength - off)
  if n = 0 then KBytes.empty else f.root.readRange off n

/-- Read exactly `count` bytes, using zeros at and beyond EOF. -/
def readPadded (f : File pageLog) (off count : Nat) : KBytes :=
  let bytes := f.readRange off count
  if bytes.len = count then bytes else bytes ++ .leaf (count - bytes.len) 0

/-- Read one byte, using zero at and beyond EOF. -/
def readByte (f : File pageLog) (off : Nat) : UInt8 :=
  ((f.readRange off 1).get? 0).getD 0

/-- A zero-tailed byte stream backed by local disk reads. -/
def toByteStream (f : File pageLog) : Streams.ByteStream := ⟨f.readByte⟩

/-- A finite stream with a byte-aligned EOF and the same local byte reader. -/
def toByteAligned (f : File pageLog) : Streams.ByteAligned :=
  ⟨{ bits := f.toByteStream.toBits
     bitLength := 8 * f.byteLength
     zeroTail := by
       intro i hi
       have h : f.byteLength - i / 8 = 0 := by omega
       simp [toByteStream, Streams.ByteStream.toBits, Streams.ByteStream.toBitVecs,
         Streams.BitVecStream.toBits, readByte, readRange, h, KBytes.get?, KBytes.empty, KBytes.len] },
   ⟨f.byteLength, rfl⟩⟩

/-- Read tile `index` of width `2 ^ widthLog` bytes into a little-endian packed value.
The low byte is the first byte of the tile. Missing high bytes are zero. -/
def readAligned (f : File pageLog) (widthLog index : Nat) : PackedLog widthLog :=
  let bytes := f.readRange (index * 2 ^ widthLog) (2 ^ widthLog)
  if bytes.len = 0 then PackedNat.zero else PackedNat.ofNatWrap (bytes.read 0 bytes.len)

/-- Read page `index`, with zero padding at EOF. -/
def readPage (f : File pageLog) (index : Nat) : Sector pageLog :=
  f.readAligned pageLog index

end File

end Silmaril.Machine.HDD
