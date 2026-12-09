module

public import Silmaril.Machine.Stream.Page.Defs
public import Silmaril.Prelude.Stream.Fixed.Thms
import Silmaril.Prelude.Stream.Thms
import Silmaril.Prelude.Stream.Operations.Finite.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Machine.Stream.Page

open Silmaril.Streams
open Silmaril.Machine.Page (Page)

variable {h : Nat}

theorem getByte_packedEquiv (p : PageContent h) (i : Fin (2 ^ h)) :
    (PageContent.packedEquiv h p).getByte i = p.read i :=
  Quotient.inductionOn p fun q => Page.getByte_toPacked q i.isLt

theorem toBytes_toFixedBits (p : PageContent h) :
    p.toFixedBits.toByteAligned.toBytes = (PageContent.packedEquiv h p).toListLE := by
  have hlen : p.toFixedBits.toByteAligned.byteLength = 2 ^ h := by
    change 8 * 2 ^ h / 8 = 2 ^ h
    omega
  apply List.ext_getElem (by simp [hlen])
  intro i hi hj
  have hib : i < 2 ^ h := by simpa [hlen] using hi
  rw [ByteAligned.getElem_toBytes, PackedNat.getElem_toListLE]
  change p.toByteStream.toBits.toBytes.get i = _
  rw [ByteStream.toBytes_toBits]
  exact (dite_eq_left hib).trans (getByte_packedEquiv p ⟨i, hib⟩).symm

theorem toPackedLE_toFixedBits (p : PageContent h) :
    p.toFixedBits.toPackedLE = PageContent.packedEquiv h p :=
  PackedNat.toListLE_injective (by omega)
    ((FixedBits.toListLE_toPackedLE _).trans (toBytes_toFixedBits p))

theorem ofFixedBits_toFixedBits (p : PageContent h) : PageContent.ofFixedBits p.toFixedBits = p := by
  change (PageContent.packedEquiv h).symm p.toFixedBits.toPackedLE = p
  rw [toPackedLE_toFixedBits, Equiv.symm_apply_apply]

theorem toFixedBits_ofFixedBits (s : FixedBits (8 * 2 ^ h)) :
    (PageContent.ofFixedBits s).toFixedBits = s := by
  apply (FixedBits.packedLEEquiv _).injective
  change (PageContent.ofFixedBits s).toFixedBits.toPackedLE = s.toPackedLE
  rw [toPackedLE_toFixedBits]
  exact (PageContent.packedEquiv h).apply_symm_apply s.toPackedLE

private theorem toBytes_page (p : Page h) :
    (PageContent.ofPage p).toFixedBits.toByteAligned.toBytes = p.toPacked.toListLE :=
  toBytes_toFixedBits (PageContent.ofPage p)

private theorem toListLE_join (l r : PackedLog h) :
    (PackedLog.join l r).toListLE = l.toListLE ++ r.toListLE := by
  have hwidth : 8 * 2 ^ (h + 1) / 8 = (8 * 2 ^ h + 8 * 2 ^ h) / 8 :=
    congrArg (· / 8) (PackedLog.width_succ h)
  unfold PackedNat.toListLE
  change KBytes.unpack (8 * 2 ^ (h + 1) / 8) (PackedNat.join l r).val = _
  rw [hwidth]
  exact PackedNat.toListLE_join l r (by omega) (by omega)

theorem toFixedBits_compose (l r : Page h) :
    (PageContent.ofPage (Page.compose l r)).toFixedBits.val =
      (PageContent.ofPage l).toFixedBits.val.cat (PageContent.ofPage r).toFixedBits.val := by
  change (PageContent.ofPage (Page.compose l r)).toFixedBits.toByteAligned.val = _
  refine Eq.trans ?_ (ByteAligned.cat_bits (PageContent.ofPage l).toFixedBits.toByteAligned
    (PageContent.ofPage r).toFixedBits.toByteAligned)
  apply congrArg (fun s : ByteAligned => s.val)
  apply ByteAligned.listEquiv.injective
  change (PageContent.ofPage (Page.compose l r)).toFixedBits.toByteAligned.toBytes =
    ((PageContent.ofPage l).toFixedBits.toByteAligned.cat
      (PageContent.ofPage r).toFixedBits.toByteAligned).toBytes
  rw [ByteAligned.toBytes_cat, toBytes_page, toBytes_page, toBytes_page, Page.toPacked_compose,
    toListLE_join]

theorem toFixedBits_left (p : Page (h + 1)) :
    (PageContent.ofPage p.left).toFixedBits.val =
      (PageContent.ofPage p).toFixedBits.val.take (8 * 2 ^ h) := by
  change (PageContent.ofPage p.left).toFixedBits.toByteAligned.val = _
  refine Eq.trans ?_ (ByteAligned.take_bits (PageContent.ofPage p).toFixedBits.toByteAligned (2 ^ h))
  apply congrArg (fun s : ByteAligned => s.val)
  apply ByteAligned.listEquiv.injective
  change (PageContent.ofPage p.left).toFixedBits.toByteAligned.toBytes =
    ((PageContent.ofPage p).toFixedBits.toByteAligned.take (2 ^ h)).toBytes
  rw [ByteAligned.toBytes_take, toBytes_page, toBytes_page, Page.toPacked_left,
    ← PackedLog.join_low_high p.toPacked, toListLE_join, PackedLog.low_join]
  exact (List.take_left' (by simp)).symm

theorem toFixedBits_right (p : Page (h + 1)) :
    (PageContent.ofPage p.right).toFixedBits.val =
      (PageContent.ofPage p).toFixedBits.val.drop (8 * 2 ^ h) := by
  change (PageContent.ofPage p.right).toFixedBits.toByteAligned.val = _
  refine Eq.trans ?_ (ByteAligned.drop_bits (PageContent.ofPage p).toFixedBits.toByteAligned (2 ^ h))
  apply congrArg (fun s : ByteAligned => s.val)
  apply ByteAligned.listEquiv.injective
  change (PageContent.ofPage p.right).toFixedBits.toByteAligned.toBytes =
    ((PageContent.ofPage p).toFixedBits.toByteAligned.drop (2 ^ h)).toBytes
  rw [ByteAligned.toBytes_drop, toBytes_page, toBytes_page, Page.toPacked_right,
    ← PackedLog.join_low_high p.toPacked, toListLE_join, PackedLog.high_join]
  exact (List.drop_left' (by simp)).symm

end Silmaril.Proofs.Machine.Stream.Page
