module

public import Silmaril.Formats.Linux.Pagemap.Capture.Thms
public import Silmaril.Formats.Linux.Pagemap.PageTable.Defs
import Silmaril.Proofs.Formats.Linux.Pagemap.PageTable

public section

namespace Silmaril.Formats.Linux.Pagemap

theorem observedPFN_eq_some_iff (result : Except InterpretError Observation) (pfn : PFN) :
    observedPFN result = some pfn ↔
      ∃ (obs : Observation) (bits : BitVec 55), result = .ok obs ∧
        obs.location = .present (.disclosed bits) ∧ pfn.number = bits.toNat :=
  Proofs.Formats.Linux.Pagemap.observedPFN_eq_some_iff result pfn

/-- For a valid present entry, a disclosed zero is a PFN and a redacted zero has
no PFN. The decision comes from the interpretation context. -/
theorem observedPFN_mask_present (layout : FlagLayout) (mode : UffdMode) (disclose : Bool)
    (raw : Raw) (hp : raw.flags.present = true) (hs : raw.flags.swapped = false)
    (hg : (layout.hasGuard && raw.flags.guard) = false)
    (hz : disclose = false → raw.payload = 0) :
    observedPFN (interpret ⟨layout, .maskPayload, disclose, mode⟩ raw) =
      if disclose then some ⟨raw.payload.toNat⟩ else none :=
  Proofs.Formats.Linux.Pagemap.observedPFN_mask_present layout mode disclose raw hp hs hg hz

/-- Swap-format records, including guard markers, supply no PFN. -/
theorem observedPFN_mask_swap_format (layout : FlagLayout) (mode : UffdMode) (disclose : Bool)
    (raw : Raw) (hp : raw.flags.present = false) (hs : raw.flags.swapped = true)
    (hz : disclose = false → raw.payload = 0) :
    observedPFN (interpret ⟨layout, .maskPayload, disclose, mode⟩ raw) = none :=
  Proofs.Formats.Linux.Pagemap.observedPFN_mask_swap_format layout mode disclose raw hp hs hz

theorem CapturedSource.lookup_observed_iff {α : Type} (index : WindowIndex α) (key : Nat)
    (record : α) :
    (CapturedSource.captured index).lookup key = .observed record ↔ index.lookup key = some record := by
  cases h : index.lookup key <;> simp [CapturedSource.lookup, h]

namespace PageTableState

theorem lookupPage_raw (state : PageTableState) (page : VirtualPage) :
    (state.lookupPage page).map PageState.raw = state.lookupPagemap page := by
  cases h : state.lookupPagemap page <;> simp [lookupPage, h]

theorem lookupPage_eq_none_iff (state : PageTableState) (page : VirtualPage) :
    state.lookupPage page = none ↔ state.lookupPagemap page = none := by
  simp [lookupPage]

/-- A backlink witnesses disclosure and equals a direct lookup of that PFN. -/
theorem lookupPage_physical (state : PageTableState) (page : VirtualPage) (record : PageState)
    (found : state.lookupPage page = some record) (physical : PhysicalPageState) :
    record.physical = some physical ↔
      ∃ bits : BitVec 55, (record.observation.map Observation.location) =
        .ok (.present (.disclosed bits)) ∧ physical = state.lookupPhysical ⟨bits.toNat⟩ :=
  Proofs.Formats.Linux.Pagemap.lookupPage_physical state page record found physical

theorem lookupPage_physical_sources (state : PageTableState) (page : VirtualPage)
    (record : PageState) (found : state.lookupPage page = some record)
    (physical : PhysicalPageState) (joined : record.physical = some physical) :
    physical.flags = state.lookupKPageFlags physical.pfn ∧
      physical.count = state.lookupKPageCount physical.pfn ∧
      physical.cgroup = state.lookupKPageCgroup physical.pfn := by
  obtain ⟨bits, _, rfl⟩ := (lookupPage_physical state page record found physical).mp joined
  exact ⟨rfl, rfl, rfl⟩

end PageTableState

end Silmaril.Formats.Linux.Pagemap
