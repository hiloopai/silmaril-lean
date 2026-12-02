module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer

open Silmaril.Formats.Arrow.Dictionary
open Stream.Mixed.Values.Replacement.Writer (Input Follows Step)
open Stream.Mixed.Values.Replacement.Writer.Internal (prepare_order follows steps_prefix)
open Stream.Mixed.Values.Zstd.Replacement (Limits TraceWire)
open Stream.Mixed.Values.Zstd.Replacement.Writer (emit)
open Stream.Mixed.Values.Zstd.Replacement.Writer.Internal (Readback emitChecked planningLimits)
open Stream.Mixed.Values.Writer (observeBase)
open Stream.Mixed.Values.Zstd.Writer (Policy)

theorem emit_readback {limits : Limits} {policy : Policy} {input : Input} {wire : KBytes}
    (written : emit limits policy input = .ok wire) : Readback limits input wire := by
  cases checked : emitChecked limits policy input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    exact result.property

theorem emit_roundtrip {limits : Limits} {policy : Policy} {input : Input} {wire : KBytes}
    (written : emit limits policy input = .ok wire) :
    ∃ bases events, bases.Perm (input.bases.map observeBase) ∧ bases.map Prod.fst = input.baseOrder ∧
      Follows input.steps events ∧
      Stream.Mixed.Values.Zstd.Replacement.read limits wire =
        .ok ⟨true, true, input.fields, bases, events, .eos (wire.len - 8)⟩ ∧
      TraceWire limits wire ⟨true, true, input.fields, bases, events, .eos (wire.len - 8)⟩ := by
  obtain ⟨ordered, _, _, _, ready, checked, parsed⟩ := emit_readback written
  obtain ⟨permutation, ids⟩ := Stream.Many.Writer.Internal.checked_order (prepare_order ready)
  have observedIds : (ordered.map observeBase).map Prod.fst = input.baseOrder := by
    rw [List.map_map]
    exact ids
  exact ⟨_, _, permutation.map observeBase, observedIds, follows checked, parsed,
    Stream.Mixed.Values.Zstd.Replacement.read_wire parsed⟩

theorem emit_prefix {limits : Limits} {earlyPolicy laterPolicy : Policy} {input : Input} {suffix : List Step}
    {earlyWire laterWire : KBytes}
    (short : emit limits earlyPolicy input = .ok earlyWire)
    (long : emit limits laterPolicy { input with steps := input.steps ++ suffix } = .ok laterWire) :
    ∃ bases earlier extra,
      Stream.Mixed.Values.Zstd.Replacement.read limits earlyWire =
        .ok ⟨true, true, input.fields, bases, earlier, .eos (earlyWire.len - 8)⟩ ∧
      Stream.Mixed.Values.Zstd.Replacement.read limits laterWire =
        .ok ⟨true, true, input.fields, bases, earlier ++ extra, .eos (laterWire.len - 8)⟩ := by
  obtain ⟨ordered, cursor, earlier, _, ready, checked, parsed⟩ := emit_readback short
  obtain ⟨ordered', cursor', later, _, ready', checked', parsed'⟩ := emit_readback long
  change Stream.Mixed.Values.Replacement.Writer.Internal.prepare (planningLimits limits) input =
    .ok (ordered', cursor') at ready'
  cases Except.ok.inj (ready.symm.trans ready')
  obtain ⟨extra, rfl⟩ := steps_prefix checked checked'
  exact ⟨_, _, extra.map Prod.fst, parsed, by simpa only [List.map_append, Input.fields] using parsed'⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer
