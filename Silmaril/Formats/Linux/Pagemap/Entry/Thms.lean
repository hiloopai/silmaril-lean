module

public import Silmaril.Formats.Linux.Pagemap.Entry.Defs
import Silmaril.Proofs.Formats.Linux.Pagemap.Entry

/-! # Pagemap codec and observation theorems -/

public section

namespace Silmaril.Formats.Linux.Pagemap

@[simp] theorem encode_decode (word : UInt64) : encode (decode word) = word :=
  Silmaril.Proofs.Formats.Linux.Pagemap.encode_decode word

@[simp] theorem decode_encode (raw : Raw) : decode (encode raw) = raw :=
  Silmaril.Proofs.Formats.Linux.Pagemap.decode_encode raw

@[simp] theorem SwapPayload.encode_decode (payload : BitVec 55) :
    (SwapPayload.decode payload).encode = payload :=
  BitVec.extractLsb'_append_extractLsb'

@[simp] theorem SwapPayload.decode_encode (payload : SwapPayload) :
    SwapPayload.decode payload.encode = payload := by
  cases payload
  simp only [SwapPayload.decode, SwapPayload.encode, SwapPayload.mk.injEq]
  exact ⟨BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left⟩

/-- Redaction preserves precisely the high bits. Any two payloads with the
same flags yield the same redacted record. -/
theorem redact_eq_iff (a b : Raw) : a.redact = b.redact ↔ a.flags = b.flags := by
  simp [Raw.redact]

theorem interpret_open_denied (layout : FlagLayout) (mode : UffdMode) (raw : Raw) :
    interpret ⟨layout, .restrictedOpen, false, mode⟩ raw = .error .openDenied := rfl

theorem interpret_masked_nonzero (layout : FlagLayout) (mode : UffdMode) (raw : Raw)
    (h : raw.payload ≠ 0) :
    interpret ⟨layout, .maskPayload, false, mode⟩ raw = .error .nonzeroMaskedPayload := by
  simp [interpret, show raw.payload ≠ 0#55 from h]
  rfl

theorem interpret_present (layout : FlagLayout) (mode : UffdMode) (disclose : Bool)
    (raw : Raw) (hp : raw.flags.present = true) (hs : raw.flags.swapped = false)
    (hg : (layout.hasGuard && raw.flags.guard) = false)
    (hz : disclose = false → raw.payload = 0) :
    (interpret ⟨layout, .maskPayload, disclose, mode⟩ raw).map Observation.location =
      .ok (.present (if disclose then .disclosed raw.payload else .redacted)) :=
  Silmaril.Proofs.Formats.Linux.Pagemap.interpret_present layout mode disclose raw hp hs hg hz

theorem interpret_swap_format (layout : FlagLayout) (mode : UffdMode) (disclose : Bool)
    (raw : Raw) (hp : raw.flags.present = false) (hs : raw.flags.swapped = true)
    (hz : disclose = false → raw.payload = 0) :
    (interpret ⟨layout, .maskPayload, disclose, mode⟩ raw).map Observation.location =
      .ok (let payload := if disclose then .disclosed (SwapPayload.decode raw.payload) else .redacted
           if layout.hasGuard && raw.flags.guard then .guard payload else .swapped payload) :=
  Silmaril.Proofs.Formats.Linux.Pagemap.interpret_swap_format layout mode disclose raw hp hs hz

theorem TraditionalReport.set_iff {m : Mapping} {mm va frame : Nat} {bit : Bool}
    (report : TraditionalReport m mm va frame bit) :
    bit = true ↔ ExactlyOneMapping m mm va frame :=
  report

theorem TraditionalReport.clear_iff {m : Mapping} {mm va frame : Nat} {bit : Bool}
    (report : TraditionalReport m mm va frame bit) :
    bit = false ↔ ¬ ExactlyOneMapping m mm va frame := by
  rw [← report.set_iff]
  cases bit <;> simp

theorem LargeAllocationReport.clear_iff {m : Mapping} {mm va frame : Nat}
    {allocation : Nat → Prop} (report : LargeAllocationReport m mm va frame allocation) :
    report.bit = false ↔ report.maybeShared = true := by
  simp [LargeAllocationReport.bit]

theorem LargeAllocationReport.cross_process_forces_clear {m : Mapping} {mm va frame : Nat}
    {allocation : Nat → Prop} (report : LargeAllocationReport m mm va frame allocation)
    (cross : CrossProcessMapping m mm allocation) : report.bit = false :=
  report.clear_iff.mpr (report.covers cross)

theorem LargeAllocationReport.set_sound {m : Mapping} {mm va frame : Nat}
    {allocation : Nat → Prop} (report : LargeAllocationReport m mm va frame allocation)
    (set : report.bit = true) : SameProcessAllocation m mm va frame allocation :=
  ⟨report.mapped, report.member, fun cross =>
    Bool.noConfusion (set.symm.trans (report.cross_process_forces_clear cross))⟩

/-- After PTE clearing, backing and prior PTE contents are absent from the
entire pagemap record. The VMA contribution can still be visible. -/
theorem cleared_observe_eq (a b : SharedPage) (h : a.vmaSoftDirty = b.vmaSoftDirty) :
    a.clearPte.observe = b.clearPte.observe := by
  simp [SharedPage.clearPte, SharedPage.observe, h]

theorem cleared_swapped_eq_never_allocated (slot : SwapPayload) (cached vmaDirty : Bool) :
    (SharedPage.mk (.swappedOut slot cached) .empty vmaDirty).observe =
      (SharedPage.mk .neverAllocated .empty vmaDirty).observe := rfl

theorem pte_only_soft_dirty_lost (backing : SharedBacking) (pfn : BitVec 55) :
    let dirty : SharedPage := ⟨backing, .present pfn true, false⟩
    let clean : SharedPage := ⟨backing, .present pfn false, false⟩
    dirty.observe.flags.softDirty = true ∧ clean.observe.flags.softDirty = false ∧
      dirty.clearPte.observe = clean.clearPte.observe :=
  ⟨rfl, rfl, rfl⟩

theorem supplementary_seek_distinguishes_swap_from_hole {swap hole : SupplementaryObservation}
    {slot : SwapPayload} {cached : Bool} (hswap : swap.Accurate (.swappedOut slot cached))
    (hhole : hole.Accurate .neverAllocated) : swap.seekDataHere ≠ hole.seekDataHere := by
  simp [hswap.seekData, hhole.seekData, SharedBacking.hasData]

theorem supplementary_data_nonresident {extra : SupplementaryObservation}
    {backing : SharedBacking} (accurate : extra.Accurate backing)
    (data : extra.seekDataHere = true) (nonresident : extra.mincoreResident = false) :
    ∃ slot, backing = .swappedOut slot false :=
  Silmaril.Proofs.Formats.Linux.Pagemap.supplementary_data_nonresident accurate data nonresident

end Silmaril.Formats.Linux.Pagemap

end
