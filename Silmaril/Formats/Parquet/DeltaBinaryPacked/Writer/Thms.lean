module

public import Silmaril.Formats.Parquet.DeltaBinaryPacked.Writer.Defs
import Silmaril.Formats.Parquet.DeltaBinaryPacked.Thms
import Silmaril.Proofs.Formats.Parquet.DeltaBinaryPacked.Writer.Readback

public section

namespace Silmaril.Formats.Parquet.DeltaBinaryPacked.Writer

/-- Successful emission has the planned byte length and reads back exactly. -/
theorem encode_checked {limits : Limits} {values : List Int64} {wire : Bytes}
    (emitted : encode limits values = .ok wire) :
    ∃ measured, Internal.plan limits values = .ok measured ∧
      wire = measured.wire ∧ Internal.Checked limits values measured wire :=
  Proofs.Formats.Parquet.DeltaBinaryPacked.Writer.encode_checked emitted

theorem encode_roundtrip {limits : Limits} {values : List Int64} {wire : Bytes}
    (emitted : encode limits values = .ok wire) :
    decode .int64 limits values.length wire = .ok values := by
  obtain ⟨_, _, _, checked⟩ := encode_checked emitted
  exact checked.2

/-- Exact parsing consumes the entire emitted extent under the same limits. -/
theorem encode_exact {limits : Limits} {values : List Int64} {wire : Bytes}
    (emitted : encode limits values = .ok wire) :
    ∃ stream : Stream, wire.length ≤ limits.bytes ∧ wire.toList = stream.wire ∧
      stream.Valid .int64 limits values.length ∧ values = stream.reconstruct .int64 := by
  obtain ⟨stream, extent, bytes, valid, recovered, _⟩ := decode_sound (encode_roundtrip emitted)
  exact ⟨stream, extent, bytes, valid, recovered⟩

end Silmaril.Formats.Parquet.DeltaBinaryPacked.Writer
