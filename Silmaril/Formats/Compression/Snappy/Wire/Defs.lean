module

public import Silmaril.Formats.Compression.Snappy.Defs

/-! # Raw Snappy block grammar and denotation, independent of the reader

This is the raw block format of Google Snappy's `format_description.txt` at
the pinned Snappy 1.2.2 revision `6af9287fbdb913f0794d0148c6aa43b58e63c8e3`
(SHA-256 `66e33c4190e7be39477864d58ad7b581ca0e65e9aca4e97e91db45256ee9a203`).
It is not the framed Snappy stream. The definitions below mention no reader
function and no resource limit.

- **Preamble (§1):** the uncompressed length as a little-endian base-128
  varint of at most five bytes, with value at most `2^32 - 1` (`Preamble`).
- **Literal (§2.1, tag low bits `00`):** for `hi = tag / 4 < 60` the literal
  has `hi + 1` bytes. For `hi ∈ {60, 61, 62, 63}`, `hi - 59` following
  little-endian bytes store `len - 1`.
- **Copy, 1-byte offset (§2.2.1, `01`):** length `4 + (tag / 4) % 8`, offset
  `256 * (tag / 32) + next byte`.
- **Copy, 2-byte offset (§2.2.2, `10`):** length `tag / 4 + 1`, offset from
  two little-endian bytes.
- **Copy, 4-byte offset (§2.2.3, `11`):** length `tag / 4 + 1`, offset from
  four little-endian bytes.

The grammar admits every field encoding the format can express, including
non-minimal varints and literal length fields. The existing
`Snappy.Tag.Denotes` gives the output meaning, and it is decoder-free. A literal
appends its bytes. A copy requires `0 < offset ≤` the output produced so far,
and appends `length` bytes, each read `offset` back from the current end, so a
copy may overlap the bytes it produces (`Deflate.copyBack`).

`Decodes stored out` holds when the whole stored block is one preamble
followed by elements, the element lengths sum to the declared length, and the
elements denote `out` from empty history. Bounded operational policy, such as
the reader's output budget and its rejection of the framed-stream identifier,
is separate. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Snappy.Wire

/-- A little-endian base-128 varint of at most `digits` bytes. Each byte
carries seven data bits; the high bit is set iff more bytes follow. -/
inductive Varint : Nat → List UInt8 → Nat → Prop where
  | last {digits : Nat} (byte : UInt8) (final : byte.toNat < 128) :
      Varint (digits + 1) [byte] byte.toNat
  | more {digits : Nat} (byte : UInt8) {rest : List UInt8} {high : Nat}
      (continues : 128 ≤ byte.toNat) :
      Varint digits rest high →
      Varint (digits + 1) (byte :: rest) (byte.toNat - 128 + 128 * high)

/-- §1: the uncompressed length, at most five varint bytes and `2^32 - 1`. -/
def Preamble (bytes : List UInt8) (length : Nat) : Prop :=
  Varint 5 bytes length ∧ length ≤ maxLength

/-- One element, §2.1 and §2.2: its exact stored bytes and its tag. -/
inductive Element : List UInt8 → Tag → Prop where
  | literalShort {tag : UInt8} {bytes : List UInt8}
      (kind : tag.toNat % 4 = 0) (short : tag.toNat / 4 < 60)
      (length : bytes.length = tag.toNat / 4 + 1) :
      Element (tag :: bytes) (.literal bytes)
  | literalLong {tag : UInt8} {field bytes : List UInt8}
      (kind : tag.toNat % 4 = 0) (long : 60 ≤ tag.toNat / 4)
      (width : field.length = tag.toNat / 4 - 59)
      (length : bytes.length = KBytes.leVal field + 1) :
      Element (tag :: (field ++ bytes)) (.literal bytes)
  | copy1 {tag low : UInt8} (kind : tag.toNat % 4 = 1) :
      Element [tag, low] (.copy (256 * (tag.toNat / 32) + low.toNat) (4 + tag.toNat / 4 % 8))
  | copy2 {tag : UInt8} {offset : List UInt8} (kind : tag.toNat % 4 = 2) (width : offset.length = 2) :
      Element (tag :: offset) (.copy (KBytes.leVal offset) (tag.toNat / 4 + 1))
  | copy4 {tag : UInt8} {offset : List UInt8} (kind : tag.toNat % 4 = 3) (width : offset.length = 4) :
      Element (tag :: offset) (.copy (KBytes.leVal offset) (tag.toNat / 4 + 1))

/-- §2: a sequence of elements consuming exactly the stored bytes. -/
inductive Elements : List UInt8 → List Tag → Prop where
  | nil : Elements [] []
  | cons {head rest : List UInt8} {tag : Tag} {tags : List Tag} :
      Element head tag → Elements rest tags → Elements (head ++ rest) (tag :: tags)

/-- A whole raw block: the preamble, then elements consuming every remaining
byte, whose lengths sum to the declared length. -/
def Block.Wire (stored : List UInt8) (block : Block) : Prop :=
  ∃ preamble elements, stored = preamble ++ elements ∧ Preamble preamble block.length ∧
    Elements elements block.tags ∧ tagsSize block.tags = block.length

/-- The stored block expands to `out`. -/
def Decodes (stored out : List UInt8) : Prop :=
  ∃ block, Block.Wire stored block ∧ Denotes [] block.tags out

end Silmaril.Formats.Compression.Snappy.Wire
