module

public import Silmaril.Formats.Parquet.PageBody.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Zstd.Defs
import Silmaril.Formats.Parquet.FlatColumn.Zstd.Thms
import Silmaril.Formats.Compression.Zstd.Format.Thms
import Silmaril.Proofs.Formats.Parquet.PageBody.Bridge

public section

namespace Silmaril.Proofs.Formats.Parquet.PageBody

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody
open Silmaril.Formats.Compression

theorem zstdPayload_slice {limits : FlatColumn.Zstd.CompressionLimits} {bounds : Payload.Bounds}
    {codecId : Int} {input output : List UInt8}
    (wire : FlatColumn.Zstd.PayloadWire limits bounds codecId input output) :
    CodecSlice codecId bounds.compressedSize bounds.expectedSize input output := by
  obtain ⟨compressed, _, expanded, _, codec⟩ := wire
  refine ⟨compressed, expanded, ?_⟩
  rcases codec with ⟨zero, same⟩ | ⟨six, header, frame, _⟩
  · subst zero
    exact ⟨.uncompressed, rfl, same⟩
  · subst six
    exact ⟨.zstd, rfl, ⟨_, header, Zstd.Format.frameWire_admitted rfl frame⟩⟩

theorem zstdPrepared_holds {limits : FlatColumn.Zstd.Limits} {params : ScalarPage.Parameters}
    {layout : FlatPage.Layout} {body : Silmaril.Formats.Bytes} {page : ScalarPage.Prepared}
    (wire : FlatColumn.Zstd.PreparedWire limits params layout body page) :
    ∃ expanded, Holds Payload.Codec.zstd.id params.sizes params.version body.toList expanded := by
  unfold FlatColumn.Zstd.PreparedWire at wire
  cases version : params.version with
  | v1 definitionEncoding repetitionEncoding =>
    rw [version] at wire
    obtain ⟨_, _, decoded, _, payload, _⟩ := wire
    have slice := zstdPayload_slice payload
    simp only [ScalarPage.Limits.payloadBounds, Nat.sub_zero] at slice
    exact ⟨.v1 decoded, ⟨_, _, rfl⟩, slice⟩
  | v2 nulls rows repetitionBytes definitionBytes isCompressed =>
    rw [version] at wire
    obtain ⟨_, _, repetition, compressedFits, uncompressedFits, _, levels, encoded, length, split, _, _,
      payload⟩ := wire
    subst repetition
    have slice := zstdPayload_slice payload
    simp only [ScalarPage.Limits.payloadBounds] at slice
    refine ⟨.v2 levels.toList page.scalars.toList, nulls, rows, 0, definitionBytes, isCompressed, rfl,
      by omega, by omega, by simpa [Silmaril.Formats.Bytes.length] using length, encoded, split, ?_⟩
    simpa [Payload.Codec.id] using slice

/-- The existing ZSTD INT32 PLAIN page callback supplies the page-body relation
for its exact body under the footer codec, within its limits. -/
theorem zstd_decodePage_holds {limits : FlatColumn.Zstd.Limits} {layout : FlatColumn.Layout}
    {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata} {header : Page.Header}
    {body : Silmaril.Formats.Bytes} {slots : List (Option Int32)}
    (decoded : FlatColumn.Zstd.decodePage limits layout leaf metadata header body = .ok slots) :
    ∃ params expanded, FlatColumn.pageParameters layout metadata.codec header = some params ∧
      Holds metadata.codec params.sizes params.version body.toList expanded ∧
      Fits limits.scalar params.sizes := by
  obtain ⟨codec, params, levels, page, values, found, valid, _, _, _, prepared, _⟩ :=
    FlatColumn.Zstd.decodePage_sound decoded
  obtain ⟨expanded, holds⟩ := zstdPrepared_holds prepared
  refine ⟨params, expanded, found, ?_, validateFor_fits valid⟩
  rw [codec]
  exact holds

end Silmaril.Proofs.Formats.Parquet.PageBody
