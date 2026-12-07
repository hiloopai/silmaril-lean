module

public import Silmaril.Formats.JsonSchema.Dasl.Defs

/-! Readers into the instance model succeed when their name and scalar readers do. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonSchema.Dasl

open Silmaril.Formats Silmaril.Formats.JsonSchema Silmaril.Formats.JsonSchema.Dasl

theorem ofRaw_isSome {K S X : Type} {key : K → Option String} {scalar : S → Option (Inst X)}
    (hk : ∀ k, (key k).isSome) (hs : ∀ s, (scalar s).isSome) {i : JsonIx} (t : RawSyn K S i) :
    (ofRaw? key scalar t).isSome := by
  induction t with
  | scalar s => exact hs s
  | list xs ih | map xs ih => simpa [ofRaw?] using ih
  | nil | objNil => rfl
  | cons x xs ihx ihxs =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ihx
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ihxs
    simp [ofRaw?, ha, hb]
  | objCons k x ms ihx ihms =>
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hk k)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ihx
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ihms
    simp [ofRaw?, ha, hb, hc]

end Silmaril.Proofs.Formats.JsonSchema.Dasl
