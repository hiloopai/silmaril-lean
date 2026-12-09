module

public import Silmaril.Prelude.Stream.Operations.Thms
public import Silmaril.Prelude.Bits.Packed.Defs
import Silmaril.Proofs.Prelude.Stream.Operations.Alignment

/-! Byte operations expand most-significant bit first per byte. Offsets and counts scale by
eight. Byte fill repeats a full eight-bit pattern. A unit search compares a single unit of the
specified type. -/

public section

namespace Silmaril.Streams

open KBits.Packed (octetBits)

theorem splitLeftLength_bits {length : Nat} (h : 1 < length) :
    splitLeftLength (8 * length) = 8 * splitLeftLength length :=
  Proofs.Prelude.Stream.Operations.Alignment.splitLeftLength_bits h

namespace ListOps

theorem length_bits (bs : List UInt8) : (bs.flatMap octetBits).length = 8 * bs.length :=
  Proofs.Prelude.Stream.Operations.Alignment.length_bits bs

theorem cat_bits (bs cs : List UInt8) :
    (bs ++ cs).flatMap octetBits = bs.flatMap octetBits ++ cs.flatMap octetBits :=
  List.flatMap_append

theorem take_bits (bs : List UInt8) (count : Nat) :
    (bs.flatMap octetBits).take (8 * count) = (bs.take count).flatMap octetBits :=
  Proofs.Prelude.Stream.Operations.Alignment.take_bits bs count

theorem drop_bits (bs : List UInt8) (count : Nat) :
    (bs.flatMap octetBits).drop (8 * count) = (bs.drop count).flatMap octetBits :=
  Proofs.Prelude.Stream.Operations.Alignment.drop_bits bs count

theorem slice_bits (bs : List UInt8) (start count : Nat) :
    slice (bs.flatMap octetBits) (8 * start) (8 * count) =
      (slice bs start count).flatMap octetBits :=
  Proofs.Prelude.Stream.Operations.Alignment.slice_bits bs start count

theorem memcpy_bits (dst src : List UInt8) (dstStart srcStart count : Nat) :
    memcpy (dst.flatMap octetBits) (8 * dstStart) (src.flatMap octetBits) (8 * srcStart)
      (8 * count) = (memcpy dst dstStart src srcStart count).flatMap octetBits :=
  Proofs.Prelude.Stream.Operations.Alignment.memcpy_bits dst src dstStart srcStart count

theorem memset_bits (dst : List UInt8) (start count : Nat) (b : UInt8) :
    (memset dst start count b).flatMap octetBits =
      (dst.flatMap octetBits).take (8 * start) ++
        (List.replicate (clippedCount dst.length start count) (octetBits b)).flatten ++
        (dst.flatMap octetBits).drop (8 * (start + clippedCount dst.length start count)) :=
  Proofs.Prelude.Stream.Operations.Alignment.memset_bits dst start count b

/-- Lexicographic comparison agrees with unsigned byte comparison at byte-aligned
windows, including proper prefixes. -/
theorem memcmp_bits (xs ys : List UInt8) (start otherStart count : Nat) :
    memcmp (xs.flatMap octetBits) (8 * start) (ys.flatMap octetBits)
      (8 * otherStart) (8 * count) = memcmp xs start ys otherStart count :=
  Proofs.Prelude.Stream.Operations.Alignment.memcmp_bits xs ys start otherStart count

/-- A byte split matches the bit split for at least two bytes. A singleton byte's bit split
has four bits per side. -/
theorem split_bits (bs : List UInt8) (h : 1 < bs.length) :
    split (bs.flatMap octetBits) =
      ((split bs).1.flatMap octetBits, (split bs).2.flatMap octetBits) :=
  Proofs.Prelude.Stream.Operations.Alignment.split_bits bs h

end ListOps

end Silmaril.Streams
