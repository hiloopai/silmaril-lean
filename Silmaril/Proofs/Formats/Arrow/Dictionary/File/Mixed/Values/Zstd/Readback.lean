module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd

open Silmaril.Formats
open Arrow (Buffer FileBlock)
open Arrow.BodyCompression (ExpandedBuffer)
open Arrow.Dictionary (readZstdBatchMessage)
open Arrow.Dictionary.File.Mixed.Values.Zstd
open Arrow.Dictionary.File.Mixed.Values.Zstd.Internal (Allowance expandBlock profile streamLimits)
open Arrow.Dictionary.Stream.Mixed.Values.Zstd.Internal (bodyLimits)
open Arrow.Dictionary.Stream.Mixed.Values.Compressed.Internal (workBeforeExpansion)

theorem expand_sound (limits : Limits) :
    Arrow.Dictionary.File.Mixed.Values.Compressed.ExpandSound (profile limits) (BodyWire limits) := by
  intro ipc input fields descriptor message allowance logical source read
  unfold profile expandBlock at read
  dsimp only at read
  cases expanded : Arrow.Dictionary.Stream.Mixed.Values.Zstd.Internal.expandStep (streamLimits limits)
      ipc input fields (allowance.state descriptor) 0 (descriptor.metadataLength - 8) message with
  | error failure => simp [expanded, Except.map] at read
  | ok result =>
    obtain ⟨_, next⟩ := result
    simp only [expanded, Except.map, Except.ok.injEq] at read
    subst logical
    exact (Arrow.Dictionary.Stream.Mixed.Values.Zstd.Internal.expand_sound _ source expanded).1

theorem node_count (limits : Limits) :
    Arrow.Dictionary.File.Mixed.Values.Compressed.NodeCountSound (BodyWire limits) := by
  intro input fields descriptor message allowance logical wire
  obtain ⟨charge, wire⟩ := wire
  obtain ⟨_, _, _, _, fit, _⟩ := wire.original
  exact fit.1

theorem buffer_at {limits : Limits} {input : KBytes} {fields : List Arrow.Field}
    {frameLimits : Arrow.Dictionary.File.Limits} {descriptor : FileBlock}
    (block : Arrow.Dictionary.File.CheckedBlock frameLimits input descriptor readZstdBatchMessage)
    (source : input.wf = true) {allowance : Allowance} {logical : List ExpandedBuffer}
    (wire : BodyWire limits input fields descriptor block.message allowance logical)
    {ordinal : Nat} {physical : Buffer} (selected : block.message.metadata.buffers[ordinal]? = some physical) :
    ∃ body buffer, logical[ordinal]? = some buffer ∧ buffer.plan.wire = physical ∧
      Arrow.BodyCompression.BufferWire
        (bodyLimits (streamLimits limits) (allowance.state descriptor)
          (workBeforeExpansion 0 (descriptor.metadataLength - 8) block.message)) body buffer ∧
      (body.slice physical.offset physical.length).toList =
        (input.toList.drop (descriptor.offset + descriptor.metadataLength + physical.offset)).take physical.length := by
  obtain ⟨charge, wire⟩ := wire
  obtain ⟨body, buffer, found, plan, checked, bytes⟩ :=
    Arrow.Dictionary.Stream.Mixed.Values.Zstd.BodyWire.buffer_at wire selected
  have extent := block.metadataLength_atLeast source
  have offset : descriptor.offset + 8 + (descriptor.metadataLength - 8) =
      descriptor.offset + descriptor.metadataLength := by omega
  refine ⟨body, buffer, found, plan, checked, ?_⟩
  exact (show _ = (input.toList.drop
    (descriptor.offset + 8 + (descriptor.metadataLength - 8) + physical.offset)).take physical.length from
    bytes).trans (by rw [offset])

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd
