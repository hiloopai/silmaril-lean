module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Many.Replacement.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Writer

/-- The public reader recovers the caller's bases in the requested order and
the exact ordered steps through EOS. The reference trace supplies each
record's active per-ID generations and expanded values. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ ordered events,
      ordered.Perm input.baseInput.bases ∧ ordered.map Prod.fst = input.baseOrder ∧
      Follows input.steps events ∧
      Many.Replacement.read limits wire =
        .ok ⟨true, input.baseInput.fields, ordered, events, .eos (wire.len - 8)⟩ ∧
      ReferencePrefix input.baseInput.fields (baseSnapshot ordered) events :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Replacement.Writer.emit_roundtrip written

/-- Extending a successful write preserves every earlier event, including
its exact typed batch and the original bases. -/
theorem emit_prefix {limits : Limits} {input : Input} {suffix : List Step} {earlyWire laterWire : KBytes}
    (short : emit limits input = .ok earlyWire)
    (long : emit limits { input with steps := input.steps ++ suffix } = .ok laterWire) :
    ∃ ordered earlier extra,
      Many.Replacement.read limits earlyWire =
        .ok ⟨true, input.baseInput.fields, ordered, earlier, .eos (earlyWire.len - 8)⟩ ∧
      Many.Replacement.read limits laterWire =
        .ok ⟨true, input.baseInput.fields, ordered, earlier ++ extra, .eos (laterWire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Replacement.Writer.emit_prefix short long

/-- An update advances only its target according to the requested kind.
All other IDs retain both their values and generations. -/
theorem replay_update (active : Dictionaries) (earlier : List Event) (id query : Int)
    (kind : Update) (entries : DictionaryValues) :
    replay active (earlier ++ [.dictionary id kind entries]) query =
      if query = id then
        (replay active earlier id).map fun (generation, values) =>
          (kind.generation generation, kind.values values entries)
      else replay active earlier query := by
  rw [Proofs.Formats.Arrow.Dictionary.Stream.Many.Replacement.Writer.replay_update]
  rfl

end Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Writer
