module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Writer.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed
open Values.Delta.Writer (Input Step Follows)
open Values.Writer (observeBase)
open Values.Zstd.Delta (TraceWire)
open Values.Zstd.Delta.Writer (emit)
open Values.Zstd.Delta.Writer.Internal (Readback profile assemble)
open Values.Zstd.Writer (Policy)

private theorem emitted {limits : Values.Zstd.Delta.Limits} {policy : Policy} {input : Input} {wire : KBytes}
    (written : emit limits policy input = .ok wire) : Readback limits input wire :=
  Values.Compressed.Delta.Writer.emit_readback (profile := profile limits) (assemble := assemble limits policy) written

theorem emit_roundtrip {limits : Values.Zstd.Delta.Limits} {policy : Policy} {input : Input} {wire : KBytes}
    (written : emit limits policy input = .ok wire) :
    ∃ bases events, bases.Perm (input.bases.map observeBase) ∧ bases.map Prod.fst = input.baseOrder ∧
      Follows input.steps events ∧
      Stream.Internal.openWith (Values.Zstd.Internal.readNormalizedSchema limits.zstd.body.schemaNameBytes)
        limits.zstd.typed.stream wire = .ok (Values.Compressed.Writer.schemaSize input.fields, (true, input.fields)) ∧
      Values.Zstd.Delta.read limits wire = .ok ⟨input.fields, bases, events, .eos (wire.len - 8)⟩ ∧
      TraceWire limits wire ⟨input.fields, bases, events, .eos (wire.len - 8)⟩ := by
  obtain ⟨bases, events, permutation, order, follows, schema, parsed⟩ :=
    Values.Compressed.Delta.Writer.roundtrip (profile := profile limits) (emitted (limits := limits) (policy := policy) written)
  exact ⟨bases, events, permutation, order, follows, schema, parsed, Values.Zstd.Delta.read_wire parsed⟩

theorem emit_prefix {limits : Values.Zstd.Delta.Limits} {policy : Policy} {input : Input} {suffix : List Step} {earlyWire laterWire : KBytes}
    (short : emit limits policy input = .ok earlyWire)
    (long : emit limits policy { input with steps := input.steps ++ suffix } = .ok laterWire) :
    ∃ bases earlier extra,
      Values.Zstd.Delta.read limits earlyWire =
        .ok ⟨input.fields, bases, earlier, .eos (earlyWire.len - 8)⟩ ∧
      Values.Zstd.Delta.read limits laterWire =
        .ok ⟨input.fields, bases, earlier ++ extra, .eos (laterWire.len - 8)⟩ :=
  Values.Compressed.Delta.Writer.prefix_readback (profile := profile limits)
    (emitted (limits := limits) (policy := policy) short) (emitted (limits := limits) (policy := policy) long)

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer
