module

public import Silmaril.Formats.Parquet.PageBody.Defs
import Silmaril.Formats.Parquet.Payload.Thms
import Silmaril.Formats.Compression.Lz4Raw.Thms
import Silmaril.Formats.Compression.Snappy.Wire.Thms
import Silmaril.Formats.Compression.ContainerSpec.Thms
import Silmaril.Formats.Compression.Gzip.Thms
public import Silmaril.Formats.Parquet.Plain.ByteArray.File.Defs
import Silmaril.Formats.Parquet.Plain.ByteArray.File.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.PageBody

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody

theorem decodes_expands {expected : Nat} {codec : Payload.Codec} {input out : List UInt8}
    (decodes : Payload.Decodes expected codec input out) (specified : Specified codec) :
    Expands codec input out := by
  cases decodes with
  | uncompressed => rfl
  | snappy parsed denotes => exact ⟨_, (Snappy.Wire.parseMember_wire parsed).1, denotes⟩
  | lz4Raw wire denotes => exact ⟨_, wire, denotes⟩
  | gzip member =>
    rw [← Gzip.member_eq_decoder] at member
    obtain ⟨header, spec⟩ := ContainerSpec.gzipMember_iff.mp member
    exact .last spec

theorem decode_specified_sound {bounds : Payload.Bounds} {codec : Payload.Codec}
    (specified : Specified codec) {input out : List UInt8}
    (read : Payload.decode bounds codec.id input = .ok out) :
    Expands codec input out ∧ input.length = bounds.compressedSize ∧
      bounds.compressedSize ≤ bounds.compressedLimit ∧ out.length = bounds.expectedSize ∧
      bounds.expectedSize ≤ bounds.outputLimit := by
  obtain ⟨codec', found, decodes, compressed, compressedFits, expanded, expandedFits⟩ :=
    Payload.decode_sound read
  rw [Payload.Codec.ofId_id] at found
  cases Option.some.inj found
  exact ⟨decodes_expands decodes specified, compressed, compressed ▸ compressedFits, expanded,
    expanded ▸ expandedFits⟩

theorem decode_specified_iff {bounds : Payload.Bounds} {codec : Payload.Codec}
    (complete : Complete codec) {input out : List UInt8} :
    Payload.decode bounds codec.id input = .ok out ↔
      Expands codec input out ∧ input.length = bounds.compressedSize ∧
        bounds.compressedSize ≤ bounds.compressedLimit ∧ out.length = bounds.expectedSize ∧
        bounds.expectedSize ≤ bounds.outputLimit := by
  have specified : Specified codec := by cases codec <;> trivial
  constructor
  · exact decode_specified_sound specified
  · rintro ⟨expands, compressed, compressedFits, expanded, expandedFits⟩
    have extent : Payload.Internal.hasLength bounds.compressedSize input = true :=
      Payload.hasLength_iff.mpr compressed
    cases codec with
    | uncompressed =>
      cases expands
      simp [Payload.decode, Nat.not_lt.mpr compressedFits, Nat.not_lt.mpr expandedFits, extent,
        Payload.Codec.id, Payload.Codec.ofId, Payload.Internal.decodeCodec, expanded, bind,
        Except.bind]
    | lz4Raw =>
      obtain ⟨block, wire, denotes⟩ := expands
      have lz4 : Lz4Raw.decode ⟨bounds.compressedSize, bounds.compressedLimit, bounds.expectedSize,
          bounds.outputLimit⟩ input = .ok out :=
        Lz4Raw.decode_complete wire denotes compressed compressedFits expanded expandedFits
      simp [Payload.decode, Nat.not_lt.mpr compressedFits, Nat.not_lt.mpr expandedFits, extent,
        Payload.Codec.id, Payload.Codec.ofId, Payload.Internal.decodeCodec, lz4, expanded, bind,
        Except.bind]
    | _ => exact complete.elim

theorem exactPayload_slice {compressed uncompressed : Nat} {codecId : Int} {input output : List UInt8}
    (exact : ScalarPage.ExactPayload compressed uncompressed codecId input output)
    (specified : ∀ codec, Payload.Codec.ofId codecId = some codec → Specified codec) :
    CodecSlice codecId compressed uncompressed input output := by
  obtain ⟨stored, expanded, codec, found, decodes⟩ := exact
  exact ⟨stored, expanded, codec, found, decodes_expands decodes (specified codec found)⟩

theorem v2Codec_specified {codecId : Int} (isCompressed : Option Bool)
    (specified : ∀ codec, Payload.Codec.ofId codecId = some codec → Specified codec) :
    ∀ codec, Payload.Codec.ofId (ScalarPage.v2Codec codecId isCompressed) = some codec →
      Specified codec := by
  intro codec found
  unfold ScalarPage.v2Codec at found
  split at found
  · exact specified codec found
  · cases Option.some.inj found
    trivial

theorem prepared_v1_holds {params : ScalarPage.Parameters} {limits : ScalarPage.Limits}
    {layout : FlatPage.Layout} {source : Silmaril.Formats.Bytes} {page : ScalarPage.Prepared}
    {definitionEncoding repetitionEncoding : Int}
    (version : params.version = .v1 definitionEncoding repetitionEncoding)
    (wire : ScalarPage.PreparedWire params limits layout source page)
    (specified : ∀ codec, Payload.Codec.ofId params.codec = some codec → Specified codec) :
    ∃ body sections, Holds params.codec params.sizes params.version source.toList (.v1 body) ∧
      FlatPage.split layout limits.levels.bytes (.v1 (Silmaril.Formats.Bytes.ofList body)) = .ok sections ∧
      FlatPage.readMask layout params.numValues limits.levels sections.definitions = .ok page.mask ∧
      page.scalars = sections.scalars := by
  unfold ScalarPage.PreparedWire at wire
  rw [version] at wire
  obtain ⟨_, _, body, sections, exact, split, mask, scalars⟩ := wire
  exact ⟨body, sections, ⟨⟨_, _, version⟩, exactPayload_slice exact specified⟩, split, mask, scalars⟩

theorem prepared_v2_holds {params : ScalarPage.Parameters} {limits : ScalarPage.Limits}
    {layout : FlatPage.Layout} {source : Silmaril.Formats.Bytes} {page : ScalarPage.Prepared}
    {nulls rows repetitionBytes definitionBytes : Nat} {isCompressed : Option Bool}
    (version : params.version = .v2 nulls rows repetitionBytes definitionBytes isCompressed)
    (wire : ScalarPage.PreparedWire params limits layout source page)
    (specified : ∀ codec, Payload.Codec.ofId params.codec = some codec → Specified codec) :
    ∃ definitions : Silmaril.Formats.Bytes,
      Holds params.codec params.sizes params.version source.toList
        (.v2 definitions.toList page.scalars.toList) ∧
      FlatPage.readMask layout params.numValues limits.levels definitions = .ok page.mask := by
  unfold ScalarPage.PreparedWire at wire
  rw [version] at wire
  obtain ⟨_, _, repetition, compressedFits, uncompressedFits, _, definitions, encoded, length, split,
    mask, _, exact⟩ := wire
  subst repetition
  refine ⟨definitions, ⟨nulls, rows, 0, definitionBytes, isCompressed, version, ?_, ?_, ?_, encoded,
    split, ?_⟩, mask⟩
  · simpa using compressedFits
  · simpa using uncompressedFits
  · simpa [Silmaril.Formats.Bytes.length] using length
  · simpa using exactPayload_slice exact (v2Codec_specified isCompressed specified)

theorem validateFor_fits {encoding : Int} {params : ScalarPage.Parameters} {limits : ScalarPage.Limits}
    {source : Silmaril.Formats.Bytes} {layout : FlatPage.Layout}
    (valid : ScalarPage.validateFor encoding params limits source = .ok layout) :
    Fits limits params.sizes := by
  unfold ScalarPage.validateFor at valid
  simp only at valid
  constructor <;> by_contra over <;> split_ifs at valid <;> omega

theorem pageParameters_codec {layout : FlatColumn.Layout} {codec : Int} {header : Page.Header}
    {params : ScalarPage.Parameters} (found : FlatColumn.pageParameters layout codec header = some params) :
    params.codec = codec := by
  unfold FlatColumn.pageParameters at found
  split at found <;> cases found <;> rfl

theorem holds_of_prepared {params : ScalarPage.Parameters} {limits : ScalarPage.Limits}
    {layout : FlatPage.Layout} {source : Silmaril.Formats.Bytes} {page : ScalarPage.Prepared}
    (wire : ScalarPage.PreparedWire params limits layout source page)
    (specified : ∀ codec, Payload.Codec.ofId params.codec = some codec → Specified codec) :
    ∃ expanded, Holds params.codec params.sizes params.version source.toList expanded := by
  cases version : params.version with
  | v1 definitionEncoding repetitionEncoding =>
    obtain ⟨body, _, holds, _⟩ := prepared_v1_holds version wire specified
    exact ⟨_, version ▸ holds⟩
  | v2 nulls rows repetitionBytes definitionBytes isCompressed =>
    obtain ⟨definitions, holds, _⟩ := prepared_v2_holds version wire specified
    exact ⟨_, version ▸ holds⟩

/-- The existing admitted PLAIN BYTE_ARRAY page callback supplies the page-body
relation for its exact framed body under the footer codec, within its limits. -/
theorem byteArray_decodePage_holds {limits : Plain.ByteArray.File.Limits} {layout : FlatColumn.Layout}
    {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata} {source : Silmaril.Formats.Bytes}
    {frame : Page.Frame} {slots : List (Option Silmaril.Formats.Bytes)}
    (decoded : Plain.ByteArray.File.decodePage limits layout leaf metadata frame.value
      (FlatColumn.frameBody source frame) = .ok slots)
    (specified : ∀ codec, Payload.Codec.ofId metadata.codec = some codec → Specified codec) :
    ∃ params expanded, FlatColumn.pageParameters layout metadata.codec frame.value = some params ∧
      Holds metadata.codec params.sizes params.version (FlatColumn.frameBody source frame).toList expanded ∧
      Fits limits.scalar params.sizes := by
  obtain ⟨params, levels, page, _, found, valid, wire, _⟩ :=
    Plain.ByteArray.File.decodePage_wire decoded
  have codec := pageParameters_codec found
  obtain ⟨expanded, holds⟩ := holds_of_prepared wire (codec ▸ specified)
  exact ⟨params, expanded, found, codec ▸ holds, validateFor_fits valid⟩

end Silmaril.Proofs.Formats.Parquet.PageBody
