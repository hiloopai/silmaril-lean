module

public import Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

public section

/-! A successful compressed-profile Schema or RecordBatch metadata read had
its input within the metadata byte cap: both readers check the cap first. -/

namespace Silmaril.Proofs.Formats.Arrow.Metadata.Size

open Silmaril Silmaril.Formats.Arrow

private theorem bindOk {ε α β : Type} {x : Except ε α} {next : α → Except ε β} {b : β} :
    (x >>= next) = .ok b ↔ ∃ a, x = .ok a ∧ next a = .ok b := by
  cases x <;> simp [bind, Except.bind]

private theorem compressedMessageParts_len {limits : Limits} {bytes : KBytes}
    {parts : Nat × Table × Nat}
    (ok : BodyCompression.compressedMessageParts limits bytes = .ok parts) :
    bytes.len ≤ limits.metadataBytes := by
  unfold BodyCompression.compressedMessageParts at ok
  by_cases large : bytes.len > limits.metadataBytes
  · simp [large, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
  · omega

theorem readSchema_len {limits : Limits} {bytes : KBytes} {fields : List Field}
    (ok : BodyCompression.readSchema limits bytes = .ok fields) :
    bytes.len ≤ limits.metadataBytes := by
  unfold BodyCompression.readSchema at ok
  obtain ⟨payload, primitive, _⟩ := bindOk.mp ok
  unfold BodyCompression.primitiveSchema at primitive
  obtain ⟨parts, partsOk, _⟩ := bindOk.mp primitive
  exact compressedMessageParts_len partsOk

theorem readMetadata_len {limits : Limits} {fields : List Field} {bytes : KBytes}
    {metadata : BodyCompression.Metadata}
    (ok : BodyCompression.readMetadata limits fields bytes = .ok metadata) :
    bytes.len ≤ limits.metadataBytes := by
  unfold BodyCompression.readMetadata BodyCompression.readMetadataFor at ok
  obtain ⟨parts, partsOk, _⟩ := bindOk.mp ok
  cases h : BodyCompression.compressedMessageParts limits bytes with
  | error e => rw [h] at partsOk; simp [Except.mapError] at partsOk
  | ok p => exact compressedMessageParts_len h

end Silmaril.Proofs.Formats.Arrow.Metadata.Size
