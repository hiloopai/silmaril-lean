module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer

open Values.Writer (observeBase)

theorem Internal.batch_slots {ordinal column : Nat} {bindings : List Values.Writer.Internal.Binding}
    {columns : List Signed.Writer.RecordColumn} {batch : Values.Batch}
    (success : Signed.Writer.Internal.expandBatchWith (Values.Writer.Internal.expandColumn ordinal)
      (.shape Signed.Writer.Internal.layoutError) column bindings columns = .ok batch) :
    batch.map original = columns.map supplied :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.batch_slots success

theorem Internal.prepare_order {limits : Values.Delta.Limits} {input : Input}
    {ordered : List (Int × Silmaril.Formats.Arrow.Writer.ColumnValues)} {cursor : Cursor input.fields}
    (prepared : prepare limits input = .ok (ordered, cursor)) :
    Many.Writer.Internal.orderBases input.baseOrder input.bases = some ordered :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.prepare_order prepared

theorem Internal.follows {limits : Many.Limits} {fields : List MixedValueField}
    {cursor : Cursor fields} {steps : List Step} {checked : List (Event × FramePlan)}
    (success : checkSteps limits cursor steps = .ok checked) : Follows steps (checked.map Prod.fst) :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.follows success

theorem Internal.steps_prefix {limits : Many.Limits} {fields : List MixedValueField}
    {cursor : Cursor fields} {steps suffix : List Step} {earlier later : List (Event × FramePlan)}
    (short : checkSteps limits cursor steps = .ok earlier)
    (long : checkSteps limits cursor (steps ++ suffix) = .ok later) :
    ∃ extra, later = earlier ++ extra :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.steps_prefix short long

/-- The public reader recovers the schema, ordered typed bases, exact updates
and original record slots, with each typed batch witnessed at its frame. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ bases events, bases.Perm (input.bases.map observeBase) ∧ bases.map Prod.fst = input.baseOrder ∧
      Follows input.steps events ∧
      Delta.read limits wire = .ok ⟨input.fields, bases, events, .eos (wire.len - 8)⟩ ∧
      TraceWire limits wire ⟨input.fields, bases, events, .eos (wire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.emit_roundtrip written

/-- Extending the steps preserves all earlier typed record observations. -/
theorem emit_prefix {limits : Limits} {input : Input} {suffix : List Step} {earlyWire laterWire : KBytes}
    (short : emit limits input = .ok earlyWire)
    (long : emit limits { input with steps := input.steps ++ suffix } = .ok laterWire) :
    ∃ bases earlier extra,
      Delta.read limits earlyWire = .ok ⟨input.fields, bases, earlier, .eos (earlyWire.len - 8)⟩ ∧
      Delta.read limits laterWire =
        .ok ⟨input.fields, bases, earlier ++ extra, .eos (laterWire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.emit_prefix short long

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer
