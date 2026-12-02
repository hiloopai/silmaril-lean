module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed
open Values.Delta.Writer (Input Step Follows)
open Values.Delta.Writer.Internal (Cursor FramePlan prepare checkSteps checkStepsWithBudget prepare_order follows steps_prefix)
open Values.Delta (Event)
open Values.Writer (observeBase)
open Values.Zstd.Delta (TraceWire)
open Values.Zstd.Delta.Writer (emit)
open Values.Zstd.Delta.Writer.Internal (Readback emitChecked planningLimits)
open Values.Zstd.Writer (Policy)

private theorem planned {limits : Many.Limits} {fields : List MixedValueField} {cursor : Cursor fields}
    {steps : List Step} {checked : List (Event × FramePlan)} {budget : Many.Writer.Internal.Budget}
    (success : checkStepsWithBudget limits cursor steps = .ok (checked, budget)) :
    checkSteps limits cursor steps = .ok checked := by
  simp [checkSteps, success, Except.map]

private theorem emitted {limits : Values.Zstd.Delta.Limits} {policy : Policy} {input : Input} {wire : KBytes}
    (written : emit limits policy input = .ok wire) : Readback limits input wire := by
  cases checked : emitChecked limits policy input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    exact result.property

theorem emit_roundtrip {limits : Values.Zstd.Delta.Limits} {policy : Policy} {input : Input} {wire : KBytes}
    (written : emit limits policy input = .ok wire) :
    ∃ bases events, bases.Perm (input.bases.map observeBase) ∧ bases.map Prod.fst = input.baseOrder ∧
      Follows input.steps events ∧
      Stream.Internal.openWith (Values.Zstd.Internal.readNormalizedSchema limits.zstd.body.schemaNameBytes)
        limits.zstd.typed.stream wire = .ok (Values.Compressed.Writer.schemaSize input.fields, (true, input.fields)) ∧
      Values.Zstd.Delta.read limits wire = .ok ⟨input.fields, bases, events, .eos (wire.len - 8)⟩ ∧
      TraceWire limits wire ⟨input.fields, bases, events, .eos (wire.len - 8)⟩ := by
  obtain ⟨ordered, _, checked, _, prepared, valid, schema, parsed⟩ := emitted written
  obtain ⟨permutation, ids⟩ := Many.Writer.Internal.checked_order (prepare_order prepared)
  have observedIds : (ordered.map observeBase).map Prod.fst = input.baseOrder := by
    rw [List.map_map]
    exact ids
  exact ⟨_, _, permutation.map observeBase, observedIds, follows (planned valid), schema, parsed,
    Values.Zstd.Delta.read_wire parsed⟩

theorem emit_prefix {limits : Values.Zstd.Delta.Limits} {policy : Policy} {input : Input} {suffix : List Step} {earlyWire laterWire : KBytes}
    (short : emit limits policy input = .ok earlyWire)
    (long : emit limits policy { input with steps := input.steps ++ suffix } = .ok laterWire) :
    ∃ bases earlier extra,
      Values.Zstd.Delta.read limits earlyWire =
        .ok ⟨input.fields, bases, earlier, .eos (earlyWire.len - 8)⟩ ∧
      Values.Zstd.Delta.read limits laterWire =
        .ok ⟨input.fields, bases, earlier ++ extra, .eos (laterWire.len - 8)⟩ := by
  obtain ⟨ordered, cursor, earlier, _, ready, checked, _, parsed⟩ := emitted short
  obtain ⟨ordered', cursor', later, _, ready', checked', _, parsed'⟩ := emitted long
  change prepare (planningLimits limits) input = .ok (ordered', cursor') at ready'
  have same := Except.ok.inj (ready.symm.trans ready')
  cases same
  obtain ⟨extra, rfl⟩ := steps_prefix (planned checked) (planned checked')
  exact ⟨_, _, extra.map Prod.fst, parsed, by simpa only [List.map_append, Input.fields] using parsed'⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer
