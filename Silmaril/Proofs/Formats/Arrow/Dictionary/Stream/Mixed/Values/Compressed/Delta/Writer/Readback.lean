module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Writer

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed
open Values.Delta.Writer (Input Step Follows)
open Values.Delta.Writer.Internal (Cursor FramePlan prepare checkSteps checkStepsWithBudget prepare_order follows steps_prefix)
open Values.Delta (Event)
open Values.Writer (observeBase)
open Values.Compressed.Delta.Writer (Profile Assemble Readback emit emitChecked)

variable {ε κ : Type} {profile : Profile ε κ}

private theorem planned {limits : Many.Limits} {fields : List MixedValueField} {cursor : Cursor fields}
    {steps : List Step} {checked : List (Event × FramePlan)} {budget : Many.Writer.Internal.Budget}
    (success : checkStepsWithBudget limits cursor steps = .ok (checked, budget)) :
    checkSteps limits cursor steps = .ok checked := by
  simp [checkSteps, success, Except.map]

theorem emit_readback [DecidableEq κ] {assemble : Assemble ε} {input : Input} {wire : KBytes}
    (written : emit profile assemble input = .ok wire) : Readback profile input wire := by
  cases checked : emitChecked profile assemble input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    exact result.property

theorem roundtrip {input : Input} {wire : KBytes} (checked : Readback profile input wire) :
    ∃ bases events, bases.Perm (input.bases.map observeBase) ∧ bases.map Prod.fst = input.baseOrder ∧
      Follows input.steps events ∧
      profile.openSchema wire = .ok (Values.Compressed.Writer.schemaSize input.fields, (true, input.fields)) ∧
      profile.read wire = .ok ⟨input.fields, bases, events, .eos (wire.len - 8)⟩ := by
  obtain ⟨ordered, _, checked, _, prepared, valid, schema, parsed⟩ := checked
  obtain ⟨permutation, ids⟩ := Many.Writer.Internal.checked_order (prepare_order prepared)
  have observedIds : (ordered.map observeBase).map Prod.fst = input.baseOrder := by
    rw [List.map_map]
    exact ids
  exact ⟨_, _, permutation.map observeBase, observedIds, follows (planned valid), schema, parsed⟩

theorem prefix_readback {input : Input} {suffix : List Step} {earlyWire laterWire : KBytes}
    (short : Readback profile input earlyWire)
    (long : Readback profile { input with steps := input.steps ++ suffix } laterWire) :
    ∃ bases earlier extra,
      profile.read earlyWire = .ok ⟨input.fields, bases, earlier, .eos (earlyWire.len - 8)⟩ ∧
      profile.read laterWire = .ok ⟨input.fields, bases, earlier ++ extra, .eos (laterWire.len - 8)⟩ := by
  obtain ⟨ordered, cursor, earlier, _, ready, checked, _, parsed⟩ := short
  obtain ⟨ordered', cursor', later, _, ready', checked', _, parsed'⟩ := long
  change prepare profile.logical input = .ok (ordered', cursor') at ready'
  have same := Except.ok.inj (ready.symm.trans ready')
  cases same
  obtain ⟨extra, rfl⟩ := steps_prefix (planned checked) (planned checked')
  exact ⟨_, _, extra.map Prod.fst, parsed, by simpa only [List.map_append, Input.fields] using parsed'⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Writer
