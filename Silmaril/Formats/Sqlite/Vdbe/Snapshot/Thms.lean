module

public import Silmaril.Formats.Sqlite.Vdbe.Snapshot.Defs
import Silmaril.Formats.Sqlite.Vacuum.Thms

public section
namespace Silmaril.Formats.Sqlite.Vdbe.Snapshot

open Silmaril.Formats
open Integrity.Integrated (check)

variable {interp : Integrity.Interpretation} {source : Bytes}

theorem Effect.checked (e : Effect interp source) :
    check .full interp source = .pass ∧ check .full interp e.bytes = .pass := by
  cases e with
  | replace plan => exact ⟨plan.checkedSource, plan.checkedOutput⟩
  | into _ _ _ hi ho => exact ⟨hi, ho⟩

theorem Effect.preserved (e : Effect interp source) :
    ∃ before after, Vacuum.decodeSupported source = .ok before ∧
      Vacuum.decodeSupported e.bytes = .ok after ∧ after.observation = before.observation := by
  cases e with
  | replace plan =>
    obtain ⟨b, a, hi, ho, ht⟩ := plan.transition
    exact ⟨b, a, hi, ho, ht.1⟩
  | into _ _ hb _ _ => exact Vacuum.compactInto_roundTrip hb

end Silmaril.Formats.Sqlite.Vdbe.Snapshot
