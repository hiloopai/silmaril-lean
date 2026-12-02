module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer

open Values.Writer (observeBase)

namespace Internal

open Arrow.Writer (ColumnValues)
open Many.Writer.Internal (Budget orderBases)

theorem prepare_order {limits : Limits} {input : Input}
    {ordered : List (Int × ColumnValues)} {cursor : Cursor input.fields}
    (prepared : prepare limits input = .ok (ordered, cursor)) :
    orderBases input.baseOrder input.bases = some ordered :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer.prepare_order prepared

theorem follows {limits : Limits} {fields : List MixedValueField}
    {cursor : Cursor fields} {steps : List Step} {checked : List (Event × FramePlan)} {budget : Budget}
    (success : checkSteps limits cursor steps = .ok (checked, budget)) :
    Follows steps (checked.map Prod.fst) :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer.follows success

theorem steps_prefix {limits : Limits} {fields : List MixedValueField}
    {cursor : Cursor fields} {steps suffix : List Step} {earlier later : List (Event × FramePlan)}
    {earlyBudget laterBudget : Budget}
    (short : checkSteps limits cursor steps = .ok (earlier, earlyBudget))
    (long : checkSteps limits cursor (steps ++ suffix) = .ok (later, laterBudget)) :
    ∃ extra, later = earlier ++ extra :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer.steps_prefix short long

end Internal

/-- The public reader recovers the exact schema feature, ordered typed bases
and updates, original slots and records at their active generations. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ bases events, bases.Perm (input.bases.map observeBase) ∧ bases.map Prod.fst = input.baseOrder ∧
      Follows input.steps events ∧
      Replacement.read limits wire = .ok ⟨input.advertised, input.fields, bases, events, .eos (wire.len - 8)⟩ ∧
      TraceWire limits wire ⟨input.advertised, input.fields, bases, events, .eos (wire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer.emit_roundtrip written

/-- A successful extension keeps the entire earlier observation even if
the added steps cause the Schema to advertise replacements. -/
theorem emit_prefix {limits : Limits} {input : Input} {suffix : List Step} {earlyWire laterWire : KBytes}
    (short : emit limits input = .ok earlyWire)
    (long : emit limits { input with steps := input.steps ++ suffix } = .ok laterWire) :
    ∃ bases earlier extra,
      Replacement.read limits earlyWire =
        .ok ⟨input.advertised, input.fields, bases, earlier, .eos (earlyWire.len - 8)⟩ ∧
      Replacement.read limits laterWire =
        .ok ⟨(input.steps ++ suffix).any Step.isReplacement, input.fields, bases, earlier ++ extra,
          .eos (laterWire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer.emit_prefix short long

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer
