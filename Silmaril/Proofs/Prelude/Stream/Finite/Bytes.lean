module

public import Silmaril.Prelude.Stream.Finite.Bytes.Defs
import Silmaril.Prelude.Stream.Finite.Views.Thms
import Silmaril.Prelude.Stream.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Prelude.Stream.Finite

open Silmaril.Streams

theorem bitLength_eq (s : ByteAligned) : s.val.bitLength = 8 * s.byteLength := by
  obtain ⟨n, hn⟩ := s.property
  simp [ByteAligned.byteLength, hn]

theorem toBytes_ofBytes (xs : List UInt8) : (ByteAligned.ofBytes xs).toBytes = xs := by
  apply List.ext_getElem
  · simp [ByteAligned.toBytes, ByteAligned.byteLength, ByteAligned.ofBytes]
  · intro i hi hx
    rw [show (ByteAligned.ofBytes xs).toBytes[i] = (ByteAligned.ofBytes xs).val.bits.toBytes.get i
      from List.getElem_ofFn hi]
    change (ByteStream.mk fun j => xs.getD j 0).toBits.toBytes.get i = xs[i]
    rw [ByteStream.toBytes_toBits]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]

theorem ofBytes_toBytes (s : ByteAligned) : ByteAligned.ofBytes s.toBytes = s := by
  have hlen := bitLength_eq s
  apply Subtype.ext
  apply FiniteValid.ext_prefix
  · simpa [ByteAligned.ofBytes, ByteAligned.toBytes] using hlen.symm
  · intro i hi
    have hbytes : s.toBytes.length = s.byteLength := List.length_ofFn
    have hi' : i < s.val.bitLength := by simpa [ByteAligned.ofBytes, hbytes, ← hlen] using hi
    have hj : i / 8 < s.toBytes.length := by omega
    change (s.toBytes.getD (i / 8) 0).toBitVec.getMsbD (i % 8) = s.val.bits.get i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [show s.toBytes[i / 8] = s.val.bits.toBytes.get (i / 8) from List.getElem_ofFn hj]
    exact congrArg (fun bits : BitStream => bits.get i) (BitStream.toBits_toBytes s.val.bits)

theorem alignedView_normalize_eq_iff (s t : ByteAlignedView) :
    s.normalize = t.normalize ↔ ByteAlignedView.prefixSetoid.r s t := by
  change s.normalize = t.normalize ↔ s.val.toList = t.val.toList
  constructor
  · intro h
    exact (FiniteRaw.toList_normalize _).symm.trans
      ((congrArg (fun a : ByteAligned => a.val.toList) h).trans (FiniteRaw.toList_normalize _))
  · intro h
    exact Subtype.ext (congrArg FiniteValid.ofList h)

theorem alignedView_normalize_ofBytes (xs : List UInt8) :
    (ByteAlignedView.ofBytes xs).normalize = ByteAligned.ofBytes xs := by
  apply Subtype.ext
  change (FiniteView.ofRaw StreamRepresentation.byte
    (ByteAligned.ofBytes xs).val.toFiniteRaw).toRaw.normalize = _
  rw [FiniteView.toRaw_ofRaw]
  exact FiniteValid.ofList_toList _

end Silmaril.Proofs.Prelude.Stream.Finite
