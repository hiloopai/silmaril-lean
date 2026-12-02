module

public import Silmaril.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip.Defs
import Silmaril.Formats.Parquet.Timestamp.FromIpc.Ordered.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Projection.Thms
import Silmaril.Formats.Arrow.TimestampStream.Ordered.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip

open Silmaril.Formats Parquet Timestamp
open Silmaril.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip
open Arrow.TimestampStream.Ordered (Stream)

private theorem bind_ok {α β ε : Type} {input : Except ε α} {next : α → Except ε β} {out : β}
    (read : (input >>= next) = .ok out) : ∃ value, input = .ok value ∧ next value = .ok out := by
  cases input with
  | error => contradiction
  | ok value => exact ⟨value, rfl, read⟩

private theorem mapError_ok {α ε δ : Type} {input : Except ε α} {wrap : ε → δ} {out : α}
    (read : input.mapError wrap = .ok out) : input = .ok out := by
  cases input <;> cases read
  rfl

theorem emit_readback {limits : Limits} {source : Stream} {wire : Bytes}
    (written : emit limits source = .ok wire) :
    ∃ projection : Leaf.Projection.Checked, FromIpc.Ordered.FooterMatches projection source ∧
      Leaf.Projection.readAll (FromIpc.Ordered.readbackLimits limits.ordered) wire (FromIpc.Ordered.ordinals source) =
        .ok ⟨projection.schema, projection.trace (FromIpc.Ordered.readbackLimits limits.ordered)⟩ ∧
      (projection.trace (FromIpc.Ordered.readbackLimits limits.ordered)).termination = .eos ∧
      Leaf.Projection.ToIpc.observation (projection.trace (FromIpc.Ordered.readbackLimits limits.ordered)) = source := by
  unfold emit at written
  obtain ⟨output, _, written⟩ := bind_ok written
  obtain ⟨_, certified, written⟩ := bind_ok written
  cases Except.ok.inj written
  obtain ⟨projection, opened, footer, eos, same⟩ := FromIpc.Ordered.certify_readback (mapError_ok certified)
  exact ⟨projection, footer, Leaf.Projection.readAll_opened opened, eos, same⟩

theorem convert_source_error {ipc : Arrow.Limits} {limits : Limits} {input : KBytes}
    {cause : Arrow.TimestampStream.Ordered.Error}
    (fits : input.len ≤ limits.ordered.writer.maxInputBytes)
    (failed : Arrow.TimestampStream.Ordered.read ipc input = .error cause) :
    convert ipc limits input = .error (.ordered (.source cause)) := by
  simp [convert, FromIpc.Ordered.readSource, Nat.not_lt.mpr fits, failed, Except.mapError, Bind.bind, Except.bind]

theorem convert_readback {ipc : Arrow.Limits} {limits : Limits} {input : KBytes} {wire : Bytes}
    (written : convert ipc limits input = .ok wire) :
    ∃ (source : Stream) (projection : Leaf.Projection.Checked) (start : Nat),
      Arrow.TimestampStream.Ordered.read ipc input = .ok source ∧
      Arrow.TimestampStream.Ordered.readSchema ipc input = .ok (source.fields, start) ∧
      Arrow.TimestampStream.Ordered.BatchesWire ipc input source.fields ipc.batches start source.batches ∧
      FromIpc.Ordered.FooterMatches projection source ∧
      Leaf.Projection.readAll (FromIpc.Ordered.readbackLimits limits.ordered) wire (FromIpc.Ordered.ordinals source) =
        .ok ⟨projection.schema, projection.trace (FromIpc.Ordered.readbackLimits limits.ordered)⟩ ∧
      (projection.trace (FromIpc.Ordered.readbackLimits limits.ordered)).termination = .eos ∧
      Leaf.Projection.ToIpc.observation (projection.trace (FromIpc.Ordered.readbackLimits limits.ordered)) = source := by
  obtain ⟨source, accepted, emitted⟩ := bind_ok written
  have ingress := mapError_ok accepted
  have read : Arrow.TimestampStream.Ordered.read ipc input = .ok source := by
    unfold FromIpc.Ordered.readSource at ingress
    split at ingress
    · contradiction
    · exact mapError_ok ingress
  obtain ⟨_, start, schema, frames⟩ := (Arrow.TimestampStream.Ordered.read_iff _ _ _).mp read
  obtain ⟨projection, footer, observed, eos, same⟩ := emit_readback emitted
  exact ⟨source, projection, start, read, schema, frames, footer, observed, eos, same⟩

end Silmaril.Proofs.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip
