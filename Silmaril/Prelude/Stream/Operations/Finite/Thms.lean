module

public import Silmaril.Prelude.Stream.Operations.Finite.Defs
public import Silmaril.Prelude.Stream.Finite.Bytes.Thms
public import Silmaril.Prelude.Bits.Packed.Defs
import Silmaril.Prelude.Stream.Operations.Thms
import Silmaril.Prelude.Stream.Operations.Alignment.Thms
import Silmaril.Proofs.Prelude.Stream.Operations.Finite
import Init.Omega

public section

namespace Silmaril.Streams

@[simp] theorem FiniteRaw.toList_toIndexed (s : FiniteRaw) : s.toIndexed.toList = s.toList := rfl

@[simp] theorem FiniteValid.toList_toIndexed (s : FiniteValid) : s.toIndexed.toList = s.toList := rfl

@[simp] theorem ByteAligned.toList_toIndexed (s : ByteAligned) : s.toIndexed.toList = s.toBytes := rfl

@[simp] theorem Indexed.toList_toFiniteValid (s : Indexed Bool) : s.toFiniteValid.toList = s.toList :=
  Proofs.Prelude.Stream.Operations.Finite.toList_toFiniteValid s

@[simp] theorem Indexed.toBytes_toByteAligned (s : Indexed UInt8) : s.toByteAligned.toBytes = s.toList :=
  Proofs.Prelude.Stream.Operations.Finite.toBytes_toByteAligned s

@[simp] theorem Indexed.byteLength_toByteAligned (s : Indexed UInt8) :
    s.toByteAligned.byteLength = s.length := by
  change 8 * s.length / 8 = s.length
  omega

@[simp] theorem ByteAlignedView.toList_toIndexed (s : ByteAlignedView) :
    s.toIndexed.toList = s.toBytes :=
  Proofs.Prelude.Stream.Operations.Finite.alignedView_toList s

/-- The underlying bits are the byte list expanded MSB first. -/
theorem ByteAligned.toList_eq_flatMap (s : ByteAligned) :
    s.val.toList = s.toBytes.flatMap KBits.Packed.octetBits :=
  Proofs.Prelude.Stream.Operations.Finite.bits_toBytes s

namespace FiniteValid

@[simp] theorem toList_cat (s t : FiniteValid) : (s.cat t).toList = s.toList ++ t.toList := by
  simp [cat, Indexed.toList_cat]

@[simp] theorem toList_take (s : FiniteValid) (count : Nat) :
    (s.take count).toList = s.toList.take count := by
  simp [take, Indexed.toList_take]

@[simp] theorem toList_drop (s : FiniteValid) (count : Nat) :
    (s.drop count).toList = s.toList.drop count := by
  simp [drop, Indexed.toList_drop]

theorem toList_slice (s : FiniteValid) (start count : Nat) :
    (s.slice start count).toList = ListOps.slice s.toList start count := by
  simp [slice, Indexed.toList_slice]

theorem toList_memcpy (dst src : FiniteValid) (dstStart srcStart count : Nat) :
    (dst.memcpy dstStart src srcStart count).toList =
      ListOps.memcpy dst.toList dstStart src.toList srcStart count := by
  simp [memcpy, Indexed.toList_memcpy]

theorem toList_memset (dst : FiniteValid) (start count : Nat) (value : Bool) :
    (dst.memset start count value).toList = ListOps.memset dst.toList start count value := by
  simp [memset, Indexed.toList_memset]

theorem toList_memchr (s : FiniteValid) (start count : Nat) (value : Bool) :
    s.memchr start count value = ListOps.memchr s.toList start count value :=
  Indexed.toList_memchr s.toIndexed start count value

theorem toList_memcmp (s t : FiniteValid) (start otherStart count : Nat) :
    s.memcmp start t otherStart count = ListOps.memcmp s.toList start t.toList otherStart count :=
  Indexed.toList_memcmp s.toIndexed t.toIndexed start otherStart count

theorem toList_split (s : FiniteValid) :
    (s.split.1.toList, s.split.2.toList) = ListOps.split s.toList := by
  simpa only [split, Indexed.toList_toFiniteValid, toList_toIndexed] using
    Indexed.toList_split s.toIndexed

theorem split_lengths (s : FiniteValid) :
    s.split.1.bitLength = splitLeftLength s.bitLength ∧
    s.split.2.bitLength = s.bitLength - splitLeftLength s.bitLength :=
  Indexed.split_lengths s.toIndexed

theorem split_reconstruct (s : FiniteValid) : s.split.1.cat s.split.2 = s :=
  listEquiv.injective <| (toList_cat _ _).trans <|
    (congrArg (fun parts : List Bool × List Bool => parts.1 ++ parts.2) (toList_split s)).trans
      (ListOps.split_reconstruct _)

end FiniteValid

namespace ByteAligned

@[simp] theorem toBytes_cat (s t : ByteAligned) : (s.cat t).toBytes = s.toBytes ++ t.toBytes := by
  simp [cat, Indexed.toList_cat]

@[simp] theorem toBytes_take (s : ByteAligned) (count : Nat) :
    (s.take count).toBytes = s.toBytes.take count := by
  simp [take, Indexed.toList_take]

@[simp] theorem toBytes_drop (s : ByteAligned) (count : Nat) :
    (s.drop count).toBytes = s.toBytes.drop count := by
  simp [drop, Indexed.toList_drop]

theorem toBytes_slice (s : ByteAligned) (start count : Nat) :
    (s.slice start count).toBytes = ListOps.slice s.toBytes start count := by
  simp [slice, Indexed.toList_slice]

theorem toBytes_memcpy (dst src : ByteAligned) (dstStart srcStart count : Nat) :
    (dst.memcpy dstStart src srcStart count).toBytes =
      ListOps.memcpy dst.toBytes dstStart src.toBytes srcStart count := by
  simp [memcpy, Indexed.toList_memcpy]

theorem toBytes_memset (dst : ByteAligned) (start count : Nat) (value : UInt8) :
    (dst.memset start count value).toBytes = ListOps.memset dst.toBytes start count value := by
  simp [memset, Indexed.toList_memset]

theorem toBytes_memchr (s : ByteAligned) (start count : Nat) (value : UInt8) :
    s.memchr start count value = ListOps.memchr s.toBytes start count value :=
  Indexed.toList_memchr s.toIndexed start count value

theorem toBytes_memcmp (s t : ByteAligned) (start otherStart count : Nat) :
    s.memcmp start t otherStart count = ListOps.memcmp s.toBytes start t.toBytes otherStart count :=
  Indexed.toList_memcmp s.toIndexed t.toIndexed start otherStart count

theorem toBytes_split (s : ByteAligned) :
    (s.split.1.toBytes, s.split.2.toBytes) = ListOps.split s.toBytes := by
  simpa only [split, Indexed.toBytes_toByteAligned, toList_toIndexed] using
    Indexed.toList_split s.toIndexed

theorem split_lengths (s : ByteAligned) :
    s.split.1.byteLength = splitLeftLength s.byteLength ∧
    s.split.2.byteLength = s.byteLength - splitLeftLength s.byteLength :=
  by simpa only [split, Indexed.byteLength_toByteAligned, ByteAligned.toIndexed] using
    Indexed.split_lengths s.toIndexed

theorem split_reconstruct (s : ByteAligned) : s.split.1.cat s.split.2 = s :=
  listEquiv.injective <| (toBytes_cat _ _).trans <|
    (congrArg (fun parts : List UInt8 × List UInt8 => parts.1 ++ parts.2) (toBytes_split s)).trans
      (ListOps.split_reconstruct _)

theorem cat_bits (s t : ByteAligned) : (s.cat t).val = s.val.cat t.val :=
  FiniteValid.listEquiv.injective <| show (s.cat t).val.toList = (s.val.cat t.val).toList by
    simp only [FiniteValid.toList_cat, toList_eq_flatMap, toBytes_cat, ListOps.cat_bits]

theorem take_bits (s : ByteAligned) (count : Nat) :
    (s.take count).val = s.val.take (8 * count) :=
  FiniteValid.listEquiv.injective <|
    show (s.take count).val.toList = (s.val.take (8 * count)).toList by
      simp only [FiniteValid.toList_take, toList_eq_flatMap, toBytes_take, ListOps.take_bits]

theorem drop_bits (s : ByteAligned) (count : Nat) :
    (s.drop count).val = s.val.drop (8 * count) :=
  FiniteValid.listEquiv.injective <|
    show (s.drop count).val.toList = (s.val.drop (8 * count)).toList by
      simp only [FiniteValid.toList_drop, toList_eq_flatMap, toBytes_drop, ListOps.drop_bits]

theorem slice_bits (s : ByteAligned) (start count : Nat) :
    (s.slice start count).val = s.val.slice (8 * start) (8 * count) :=
  FiniteValid.listEquiv.injective <|
    show (s.slice start count).val.toList = (s.val.slice (8 * start) (8 * count)).toList by
      simp only [FiniteValid.toList_slice, toList_eq_flatMap, toBytes_slice, ListOps.slice_bits]

theorem memcpy_bits (dst src : ByteAligned) (dstStart srcStart count : Nat) :
    (dst.memcpy dstStart src srcStart count).val =
      dst.val.memcpy (8 * dstStart) src.val (8 * srcStart) (8 * count) :=
  FiniteValid.listEquiv.injective <| show (dst.memcpy dstStart src srcStart count).val.toList =
    (dst.val.memcpy (8 * dstStart) src.val (8 * srcStart) (8 * count)).toList by
      simp only [FiniteValid.toList_memcpy, toList_eq_flatMap, toBytes_memcpy, ListOps.memcpy_bits]

theorem memcmp_bits (s t : ByteAligned) (start otherStart count : Nat) :
    s.val.memcmp (8 * start) t.val (8 * otherStart) (8 * count) =
      s.memcmp start t otherStart count := by
  simp only [FiniteValid.toList_memcmp, toBytes_memcmp, toList_eq_flatMap, ListOps.memcmp_bits]

end ByteAligned

end Silmaril.Streams
