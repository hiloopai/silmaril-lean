module

public import Silmaril.Formats.Linux.Pagemap.Entry.Defs
import Std.Tactic.BVDecide

public section

namespace Silmaril.Proofs.Formats.Linux.Pagemap

open Silmaril.Formats.Linux.Pagemap

theorem encode_decode (word : UInt64) : encode (decode word) = word := by
  apply UInt64.toBitVec_inj.mp
  simp only [encode, decode, WireFlags.bits55to60, UInt64.toBitVec_ofBitVec]
  generalize word.toBitVec = bits
  bv_decide

theorem decode_encode (raw : Raw) : decode (encode raw) = raw := by
  obtain ⟨payload, ⟨softDirty, exclusive, uffd, guard, reserved, file, swapped, present⟩⟩ := raw
  simp only [decode, encode, WireFlags.bits55to60, Raw.mk.injEq, WireFlags.mk.injEq]
  constructor
  · bv_decide
  · repeat' constructor <;> bv_decide

theorem interpret_present (layout : FlagLayout) (mode : UffdMode) (disclose : Bool)
    (raw : Raw) (hp : raw.flags.present = true) (hs : raw.flags.swapped = false)
    (hg : (layout.hasGuard && raw.flags.guard) = false)
    (hz : disclose = false → raw.payload = 0) :
    (interpret ⟨layout, .maskPayload, disclose, mode⟩ raw).map Observation.location =
      .ok (.present (if disclose then .disclosed raw.payload else .redacted)) := by
  have noGuard : ¬ (layout.hasGuard = true ∧ raw.flags.guard = true) := by
    intro h
    simp [h.1, h.2] at hg
  cases disclose
  · simp [interpret, hp, hs, noGuard, hz rfl, Except.map]
    rfl
  · simp [interpret, hp, hs, noGuard, Except.map]
    rfl

theorem interpret_swap_format (layout : FlagLayout) (mode : UffdMode) (disclose : Bool)
    (raw : Raw) (hp : raw.flags.present = false) (hs : raw.flags.swapped = true)
    (hz : disclose = false → raw.payload = 0) :
    (interpret ⟨layout, .maskPayload, disclose, mode⟩ raw).map Observation.location =
      .ok (let payload := if disclose then .disclosed (SwapPayload.decode raw.payload) else .redacted
           if layout.hasGuard && raw.flags.guard then .guard payload else .swapped payload) := by
  cases disclose
  · simp [interpret, hp, hs, hz rfl, Except.map]
    rfl
  · simp [interpret, hp, hs, Except.map]
    rfl

theorem supplementary_data_nonresident {extra : SupplementaryObservation}
    {backing : SharedBacking} (accurate : extra.Accurate backing)
    (data : extra.seekDataHere = true) (nonresident : extra.mincoreResident = false) :
    ∃ slot, backing = .swappedOut slot false := by
  have hasData := accurate.seekData.symm.trans data
  have inMemory := accurate.mincore.symm.trans nonresident
  cases backing with
  | neverAllocated => cases hasData
  | resident => cases inMemory
  | swappedOut slot cached => exact ⟨slot, congrArg (SharedBacking.swappedOut slot) inMemory⟩

end Silmaril.Proofs.Formats.Linux.Pagemap

end
