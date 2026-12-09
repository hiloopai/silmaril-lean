module

public import Silmaril.Prelude.Stream.Lowering.Defs
public import Silmaril.Prelude.Bytes.Like
import Silmaril.Prelude.Stream.Finite.Bytes.Thms
import Silmaril.Prelude.Bits.Thms
import Silmaril.Prelude.Bytes.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Prelude.Stream.Lowering

open Silmaril Silmaril.Streams

theorem toBytes_toByteAligned_eq {α : Type*} [StreamLowering α]
    (a : α) (ha : 8 ∣ StreamLowering.bitLength a) (xs : List UInt8)
    (hlen : xs.length = StreamLowering.bitLength a / 8)
    (hget : ∀ i, i < xs.length → (StreamLowering.toBytes a).get i = xs.getD i 0) :
    (StreamLowering.toByteAligned a ha).toBytes = xs := by
  have hlength : (StreamLowering.toByteAligned a ha).toBytes.length = xs.length :=
    (ByteAligned.length_toBytes _).trans hlen.symm
  apply List.ext_getElem hlength
  intro i hi hxi
  rw [ByteAligned.getElem_toBytes _ i hi]
  change ((StreamLowering.toBits a).toBytes).get i = xs[i]
  rw [← StreamLowering.toBytes_eq, hget i hxi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hxi, Option.getD_some]

theorem kbytes_toByteStream_get_of_denote {t : KBytes} {bs : List UInt8}
    (h : BytesLike.denote t bs) (i : Nat) : t.toByteStream.get i = bs.getD i 0 := by
  obtain ⟨hwf, rfl⟩ := BytesLike.KBytes.denote_iff.mp h
  change (t.get? i).getD 0 = _
  rw [KBytes.get?_eq t hwf, List.getD_eq_getElem?_getD]

theorem kbits_toBitStream_get_eq (t : KBits) (hwf : t.wf = true) (i : Nat) :
    t.toBitStream.get i = t.toList.getD i false := by
  by_cases hi : i < t.len
  · have h := t.read_repr i 1 hwf (by omega) 7
    simpa [KBits.toBitStream, hi, KBits.Packed.pbit, KBits.Packed.pos] using h
  · have h : t.toList.length ≤ i := by
      simpa [KBits.length_toList t hwf] using Nat.le_of_not_gt hi
    simp [KBits.toBitStream, hi, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

end Silmaril.Proofs.Prelude.Stream.Lowering
