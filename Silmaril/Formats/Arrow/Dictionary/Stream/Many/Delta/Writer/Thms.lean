module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Many.Delta.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Writer

/-- The public reader recovers the caller's bases in the requested order and
the exact ordered steps through EOS. Every record expands against the
reference snapshot at its own frame. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ ordered events,
      ordered.Perm input.baseInput.bases ∧ ordered.map Prod.fst = input.baseOrder ∧
      Follows input.steps events ∧
      Many.Delta.read limits wire =
        .ok ⟨input.baseInput.fields, ordered, events, .eos (wire.len - 8)⟩ ∧
      ReferencePrefix input.baseInput.fields (fun id => ordered.lookup id) events :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Delta.Writer.emit_roundtrip written

/-- Extending a successful write preserves every earlier event, including
its exact typed batch and the original bases. -/
theorem emit_prefix {limits : Limits} {input : Input} {suffix : List Step} {earlyWire laterWire : KBytes}
    (short : emit limits input = .ok earlyWire)
    (long : emit limits { input with steps := input.steps ++ suffix } = .ok laterWire) :
    ∃ ordered earlier extra,
      Many.Delta.read limits earlyWire =
        .ok ⟨input.baseInput.fields, ordered, earlier, .eos (earlyWire.len - 8)⟩ ∧
      Many.Delta.read limits laterWire =
        .ok ⟨input.baseInput.fields, ordered, earlier ++ extra, .eos (laterWire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Delta.Writer.emit_prefix short long

/-- At an append boundary, replay preserves every lookup at a different ID. -/
theorem replay_append_other (active : Dictionaries) (earlier : List Event) (id query : Int)
    (entries : DictionaryValues) (different : query ≠ id) :
    replay active (earlier ++ [.append id entries]) query = replay active earlier query :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Delta.Writer.replay_append_other
    active earlier id query entries different

end Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Writer
