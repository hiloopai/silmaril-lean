module

public import Silmaril.Prelude.Stream.Lowering.Defs
public import Silmaril.Prelude.Stream.Finite.Views.Thms
public import Silmaril.Prelude.Stream.Finite.Bytes.Thms
public import Silmaril.Prelude.Bytes.Like
import Silmaril.Prelude.Bits.Thms
import Silmaril.Prelude.Bytes.Thms
import Silmaril.Prelude.Stream.Operations.Finite.Thms
import Silmaril.Proofs.Prelude.Stream.Lowering.Basic
import Init.Omega

/-! # Carrier lowerings and their finite list observations -/

public section

namespace Silmaril.Streams.StreamLowering

variable {α : Type*} [StreamLowering α]

theorem isFinite (a : α) : IsFinite (toBits a) :=
  (toFiniteValid a).isFinite

@[simp] theorem toRaw_toFiniteView {β : Type} (rep : StreamRepresentation β) (a : α) :
    (toFiniteView rep a).toRaw = toFiniteRaw a :=
  FiniteView.toRaw_ofRaw _

/-- A direct byte reader agrees with a byte spelling when the length and indexed reads agree. -/
theorem toBytes_toByteAligned_eq (a : α) (ha : 8 ∣ bitLength a) (xs : List UInt8)
    (hlen : xs.length = bitLength a / 8)
    (hget : ∀ i, i < xs.length → (toBytes a).get i = xs.getD i 0) :
    (toByteAligned a ha).toBytes = xs :=
  Proofs.Prelude.Stream.Lowering.toBytes_toByteAligned_eq a ha xs hlen hget

@[simp] theorem toList_bits (xs : List Bool) : (toFiniteValid xs).toList = xs :=
  FiniteValid.toList_ofList xs

@[simp] theorem toBytes_list (xs : List UInt8) :
    (toByteAligned xs ⟨xs.length, rfl⟩).toBytes = xs :=
  ByteAligned.toBytes_ofBytes xs

end Silmaril.Streams.StreamLowering

namespace Silmaril

open Streams

/-- The direct query agrees with the existing byte-list denotation, including zero EOF. -/
theorem KBytes.toByteStream_get_of_denote {t : KBytes} {bs : List UInt8}
    (h : BytesLike.denote t bs) (i : Nat) : t.toByteStream.get i = bs.getD i 0 :=
  Proofs.Prelude.Stream.Lowering.kbytes_toByteStream_get_of_denote h i

theorem KBytes.toByteStream_get_eq (t : KBytes) (hwf : t.wf = true) (i : Nat) :
    t.toByteStream.get i = t.toList.getD i 0 :=
  t.toByteStream_get_of_denote (BytesLike.KBytes.toList_sound hwf) i

/-- The finite byte-aligned view of a well-formed kernel tree spells its bytes. -/
@[simp] theorem KBytes.lowered_toBytes (t : {t : KBytes // t.wf = true}) :
    (StreamLowering.toByteAligned t ⟨t.val.len, rfl⟩).toBytes = t.val.toList := by
  apply StreamLowering.toBytes_toByteAligned_eq
  · rw [KBytes.length_toList _ t.property]; change t.val.len = 8 * t.val.len / 8; omega
  · exact fun i _ => t.val.toByteStream_get_eq t.property i

/-- The finite bit view expands the same bytes MSB first within each octet. -/
theorem KBytes.lowered_toList (t : {t : KBytes // t.wf = true}) :
    (StreamLowering.toFiniteValid t).toList = t.val.toList.flatMap KBits.Packed.octetBits := by
  let s := StreamLowering.toByteAligned t ⟨t.val.len, rfl⟩
  exact s.toList_eq_flatMap.trans
    (congrArg (fun bs => bs.flatMap KBits.Packed.octetBits) (KBytes.lowered_toBytes t))

/-- The guided bit query agrees with the list semantics, including false EOF. -/
theorem KBits.toBitStream_get_eq (t : KBits) (hwf : t.wf = true) (i : Nat) :
    t.toBitStream.get i = t.toList.getD i false :=
  Proofs.Prelude.Stream.Lowering.kbits_toBitStream_get_eq t hwf i

theorem KBits.lowered_toFiniteValid (t : {t : KBits // t.wf = true}) :
    StreamLowering.toFiniteValid t = FiniteValid.ofList t.val.toList := by
  apply FiniteValid.ext_prefix
  · exact (KBits.length_toList _ t.property).symm
  · exact fun i _ => t.val.toBitStream_get_eq t.property i

end Silmaril
