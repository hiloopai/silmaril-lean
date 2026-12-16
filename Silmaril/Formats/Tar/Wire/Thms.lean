module

public import Silmaril.Formats.Tar.Wire.Defs
import Silmaril.Proofs.Formats.Tar.Wire.Pax

public section

namespace Silmaril.Formats.Tar.Wire

theorem block_roundtrip (b : RawBlock) : block? b.data = some b :=
  Blob.Decoder.roundtrip (codec := ByteStruct.codec RawBlock) b

theorem block_exact {bytes : ByteArray} {b : RawBlock} (h : block? bytes = some b) :
    b.data = bytes := by
  change (if h : bytes.size = 512 then some ⟨bytes, h⟩ else none) = some b at h
  split at h <;> cases h
  rfl

theorem header_block {bytes : ByteArray} {h : Header} (ok : header? bytes = some h) :
    block? bytes = some h.block := by
  simp only [header?, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨b, hb, ok⟩ := ok
  split at ok <;> (try split at ok) <;> cases ok; exact hb

theorem header_exact {bytes : ByteArray} {h : Header} (ok : header? bytes = some h) :
    h.block.data = bytes ∧ bytes.size = 512 ∧
      storedChecksum? h.block = some (headerChecksum bytes.data.toList) := by
  rw [← block_exact (header_block ok)]
  exact ⟨rfl, h.block.size_eq, h.checksum⟩

theorem pax_exact {payload : List UInt8} {rs : List PaxRecord} (ok : pax? payload = some rs) :
    rs.flatMap PaxRecord.bytes = payload :=
  Proofs.Formats.Tar.Wire.pax_exact ok

theorem block_geometry (abi : ScalarABI.Target) :
    (layoutIn abi Block).toPair = (512, 1) := by
  cases abi <;> decide +kernel

theorem overlay_offsets :
    Ustar.defaultLayout.offset Ustar.field.«prefix» = 345 ∧
    OldGNU.defaultLayout.offset OldGNU.field.atime = 345 ∧
    Star.defaultLayout.offset Star.field.«prefix» = 345 := by decide +kernel

theorem sparseSlot_fits (slot : SparseSlot) : slot.span.Fits 512 := by
  cases slot <;> rename_i i <;> revert i <;> decide +kernel

theorem mode_read (s : Ustar) :
    Ustar.getter.mode.read? () (Ustar.byteLayout.encode s) = some s.mode :=
  Ustar.getter.mode.read_encode s

theorem v7_pointerFree : PointerFree V7 := inferInstance

theorem block_coherent : PointerMeta.Full Block ScalarABI.CScalar := inferInstance

theorem block_coherentIn {A : Type} (abi : A) [ABI.Aligned abi ScalarABI.CScalar] :
    PointerMeta.FullIn abi Block ScalarABI.CScalar := inferInstance

theorem block_pointerFree : PointerFree Block := inferInstance

theorem block_tree_free {A : Type} (abi : A) [ABI.Aligned abi ScalarABI.CScalar] :
    PointerMeta.ofTree PointerMeta.scalar (treeIn abi Block) = .free :=
  (PointerMeta.FullIn.agrees abi Block ScalarABI.CScalar).2.2.1.symm.trans (PointerFree.free Block)

theorem block_payloads (v : Fin 7) :
    PointerMeta.either Block v = [] ∧ PointerMeta.unknown Block v = [] := by
  revert v; decide +kernel

end Silmaril.Formats.Tar.Wire
