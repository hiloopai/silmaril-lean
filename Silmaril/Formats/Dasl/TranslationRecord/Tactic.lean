module

public import Silmaril.Formats.Dasl.TranslationRecord.Thms
public meta import Lean.Elab.Tactic

public section

namespace Silmaril.Formats.Dasl.TranslationRecord

/-- Replay the selected wire, record and manifest using the supplied adapter
soundness theorem. The model, binding, coverage and memory remain goals. -/
macro "dasl_replay " wire:term " as " record:term " against " manifest:term " using " sound:term : tactic =>
  `(tactic|
    refine wire_sound $manifest $sound (bytes := $wire) (r := $record)
      (by decide +kernel) ?model ?binding ?coverage ?memory)

/-- Reuse a kernel-checked wire equality when reducing the parser directly
would duplicate an existing decode proof. -/
macro "dasl_replay " wire:term " as " record:term " against " manifest:term " using " sound:term
    " decoded_by " decoded:term : tactic =>
  `(tactic|
    refine wire_sound $manifest $sound (bytes := $wire) (r := $record)
      (Option.filter_eq_some_iff.mpr ⟨$decoded, by decide +kernel⟩) ?model ?binding ?coverage ?memory)

end Silmaril.Formats.Dasl.TranslationRecord
