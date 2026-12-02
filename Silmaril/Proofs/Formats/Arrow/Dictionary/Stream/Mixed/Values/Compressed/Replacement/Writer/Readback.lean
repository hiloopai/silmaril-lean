module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Writer

open Silmaril.Formats.Arrow.Dictionary
open Stream.Mixed.Values.Replacement.Writer (Input Follows Step)
open Stream.Mixed.Values.Replacement.Writer.Internal (prepare_order follows steps_prefix)
open Stream.Mixed.Values.Compressed.Replacement (Trace)
open Stream.Mixed.Values.Compressed.Replacement.Writer
open Stream.Mixed.Values.Writer (observeBase)
variable {ε κ : Type} [DecidableEq κ] {profile : Profile ε κ} {input : Input}

theorem emit_readback {assemble : Assemble ε} {wire : KBytes}
    (written : emit profile assemble input = .ok wire) : Readback profile input wire := by
  cases checked : emitChecked profile assemble input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    exact result.property

theorem emit_roundtrip {assemble : Assemble ε} {wire : KBytes} {Wire : KBytes → Trace κ → Prop}
    (sound : ∀ {input trace}, profile.read input = .ok trace → Wire input trace)
    (written : emit profile assemble input = .ok wire) :
    ∃ bases events, bases.Perm (input.bases.map observeBase) ∧ bases.map Prod.fst = input.baseOrder ∧
      Follows input.steps events ∧
      profile.read wire =
        .ok ⟨true, true, input.fields, bases, events, .eos (wire.len - 8)⟩ ∧
      Wire wire ⟨true, true, input.fields, bases, events, .eos (wire.len - 8)⟩ := by
  obtain ⟨ordered, _, _, _, ready, checked, parsed⟩ := emit_readback written
  obtain ⟨permutation, ids⟩ := Stream.Many.Writer.Internal.checked_order (prepare_order ready)
  have observedIds : (ordered.map observeBase).map Prod.fst = input.baseOrder := by
    rw [List.map_map]
    exact ids
  exact ⟨_, _, permutation.map observeBase, observedIds, follows checked, parsed,
    sound parsed⟩

theorem emit_prefix {early later : Assemble ε} {suffix : List Step}
    {earlyWire laterWire : KBytes}
    (short : emit profile early input = .ok earlyWire)
    (long : emit profile later { input with steps := input.steps ++ suffix } = .ok laterWire) :
    ∃ bases earlier extra,
      profile.read earlyWire =
        .ok ⟨true, true, input.fields, bases, earlier, .eos (earlyWire.len - 8)⟩ ∧
      profile.read laterWire =
        .ok ⟨true, true, input.fields, bases, earlier ++ extra, .eos (laterWire.len - 8)⟩ := by
  obtain ⟨ordered, cursor, earlier, _, ready, checked, parsed⟩ := emit_readback short
  obtain ⟨ordered', cursor', later, _, ready', checked', parsed'⟩ := emit_readback long
  change Stream.Mixed.Values.Replacement.Writer.Internal.prepare profile.logical input =
    .ok (ordered', cursor') at ready'
  cases Except.ok.inj (ready.symm.trans ready')
  obtain ⟨extra, rfl⟩ := steps_prefix checked checked'
  exact ⟨_, _, extra.map Prod.fst, parsed, by simpa only [List.map_append, Input.fields] using parsed'⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Writer
