module

public import Silmaril.Formats.Linux.Pagemap.PageTable.Defs

public section

namespace Silmaril.Proofs.Formats.Linux.Pagemap

open Silmaril.Formats.Linux.Pagemap

theorem observedPFN_eq_some_iff (result : Except InterpretError Observation) (pfn : PFN) :
    observedPFN result = some pfn ↔
      ∃ (obs : Observation) (bits : BitVec 55), result = .ok obs ∧
        obs.location = .present (.disclosed bits) ∧ pfn.number = bits.toNat := by
  cases result with
  | error reason => simp [observedPFN, Except.map, Except.toOption]
  | ok obs =>
    cases obs with
    | mk location pageShift softDirty exclusive uffd fileOrSharedAnon =>
      cases location with
      | present visibility =>
        cases visibility <;> simp [observedPFN, Except.map, Except.toOption,
          Location.disclosedPFN, ← PFN.mk.injEq, eq_comm]
      | swapped | notPresent | guard =>
        simp [observedPFN, Except.map, Except.toOption, Location.disclosedPFN]

theorem observedPFN_mask_present (layout : FlagLayout) (mode : UffdMode) (disclose : Bool)
    (raw : Raw) (hp : raw.flags.present = true) (hs : raw.flags.swapped = false)
    (hg : (layout.hasGuard && raw.flags.guard) = false)
    (hz : disclose = false → raw.payload = 0) :
    observedPFN (interpret ⟨layout, .maskPayload, disclose, mode⟩ raw) =
      if disclose then some ⟨raw.payload.toNat⟩ else none := by
  rw [observedPFN, interpret_present layout mode disclose raw hp hs hg hz]
  cases disclose <;> rfl

theorem observedPFN_mask_swap_format (layout : FlagLayout) (mode : UffdMode) (disclose : Bool)
    (raw : Raw) (hp : raw.flags.present = false) (hs : raw.flags.swapped = true)
    (hz : disclose = false → raw.payload = 0) :
    observedPFN (interpret ⟨layout, .maskPayload, disclose, mode⟩ raw) = none := by
  rw [observedPFN, interpret_swap_format layout mode disclose raw hp hs hz]
  cases layout.hasGuard && raw.flags.guard <;>
    rfl

theorem lookupPage_physical (state : PageTableState) (page : VirtualPage) (record : PageState)
    (found : state.lookupPage page = some record) (physical : PhysicalPageState) :
    record.physical = some physical ↔
      ∃ bits : BitVec 55, (record.observation.map Observation.location) =
        .ok (.present (.disclosed bits)) ∧ physical = state.lookupPhysical ⟨bits.toNat⟩ := by
  unfold PageTableState.lookupPage at found
  cases hraw : state.lookupPagemap page with
  | none => simp [hraw] at found
  | some raw =>
    simp only [hraw, Option.map_some, Option.some.injEq] at found
    subst record
    simp only [Option.map_eq_some_iff]
    constructor
    · rintro ⟨pfn, hkey, rfl⟩
      obtain ⟨obs, bits, obsEq, loc, key⟩ := (observedPFN_eq_some_iff _ _).mp hkey
      cases pfn
      cases key
      exact ⟨bits, by simp [obsEq, Except.map, loc], rfl⟩
    · rintro ⟨bits, loc, rfl⟩
      refine ⟨⟨bits.toNat⟩, ?_, rfl⟩
      change observedPFN (interpret state.metadata.context raw) = _
      rw [observedPFN, loc]
      rfl

end Silmaril.Proofs.Formats.Linux.Pagemap
