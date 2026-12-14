module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Examples
import all Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray.Examples
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.PageBody.Collection.Thms
import Silmaril.Formats.Parquet.Footer.Validation.FlatInt32.Thms
import all Silmaril.Formats.Parquet.Footer.Metadata.Examples
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import all Silmaril.Formats.Parquet.FlatColumn.Defs

/-! Two optional columns in one plaintext file. The original 21-byte page
header applies to both bodies. Physical tags differ in the two leaf and
chunk records. Every typed span is relative to the 88-byte footer. -/

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples

open Silmaril.Relational ThriftCompact ThriftCompact.Wire Footer.Wire
open FlatColumn.Expanded.OrderedInt32.Examples
  (shortInt encodings singlePath encodingWire metadataSpans chunkSpans chunkWire optionalFrame optionalFrames)
open FlatColumn.Expanded.OptionalChunkBytesExamples (headerBytes)

private def types (path : List String) : Footer.FlatType :=
  if path = ["b"] then .byteArray else .int32

private def name (b : Bool) := if b then "b" else "y"
private def char (b : Bool) : UInt8 := if b then 98 else 121
private def typeByte (b : Bool) : UInt8 := if b then 12 else 2
private def field (b : Bool) : String × Kind :=
  (name b, if b then .byteArray .optional else .int32 .optional)

private def chunk (b : Bool) : Footer.ColumnChunk :=
  ⟨0, ⟨(field b).2.physical, [0, 3], [name b], 0, 2, 27, 27, if b then 31 else 4,
    none, none, none, none⟩, none, none, none, none⟩

private def root : Footer.SchemaElement := ⟨none, none, none, "s", some 2⟩
private def group : Footer.RowGroup := ⟨[chunk false, chunk true], 54, 2, none, none⟩
def metadata : Footer.Metadata := ⟨2, [root, leaf (field false), leaf (field true)], 2, [group], none⟩

private def footer : List UInt8 :=
  [21, 4, 25, 60, 72, 1, 115, 21, 4, 0, 21, 2, 37, 2, 24, 1, 121, 0, 21, 12, 37, 2, 24, 1, 98, 0,
   22, 4, 25, 28, 25, 44,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 121, 21, 0, 22, 4, 22, 54, 22, 54, 38, 8, 0, 0,
   38, 0, 28, 21, 12, 25, 37, 0, 6, 25, 24, 1, 98, 21, 0, 22, 4, 22, 54, 22, 54, 38, 62, 0, 0,
   22, 108, 22, 4, 0, 0]

def source : Bytes := .ofList ([80, 65, 82, 49] ++ headerBytes ++ [3, 1, 5, 0, 0, 0] ++
  headerBytes ++ [3, 2, 0, 0, 0, 0] ++ footer ++ [88, 0, 0, 0, 80, 65, 82, 49])

private def reader : Traversal.Reader := ⟨Footer.fileBytes source 58 146, {}, .canonical⟩
private theorem slice : reader.source.toList = footer := by decide +kernel

private def rootSpans : List Traversal.Field := [⟨4, .payload .binary, 5, 7⟩, ⟨5, .payload .i32, 8, 9⟩]
private def leafSpans (s : Nat) : List Traversal.Field :=
  [⟨1, .payload .i32, s + 1, s + 2⟩, ⟨3, .payload .i32, s + 3, s + 4⟩, ⟨4, .payload .binary, s + 5, s + 7⟩]
private def groupSpans : List Traversal.Field :=
  [⟨1, .payload .list, 31, 82⟩, ⟨2, .payload .i64, 83, 84⟩, ⟨3, .payload .i64, 85, 86⟩]
private def fileSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 1, 2⟩, ⟨2, .payload .list, 3, 26⟩, ⟨3, .payload .i64, 27, 28⟩, ⟨4, .payload .list, 29, 87⟩]

private theorem rootIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits d 0 4 ((footer.drop 4).take 6) rootSpans := by
  refine .field (.value (v := .binary [115]) (header := [72]) (payload := [1, 115])
    (FieldHeaderWire.single (delta := 4) rfl (by decide) (by decide) rfl (by decide))
    (.binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by decide))
    (by simp [Wire.Value.Fits, reader])) ?_
  exact .field (shortInt 4 5 .i32 2 21 4 1 (by decide)) .stop

private theorem leafIndex (d s : Nat) (b : Bool) :
    IndexedFieldsWire .canonical reader.limits d 0 s [21, typeByte b, 37, 2, 24, 1, char b, 0] (leafSpans s) := by
  refine .field (shortInt 0 1 .i32 (if b then 6 else 1) 21 (typeByte b) 1 (by cases b <;> decide)) ?_
  refine .field (shortInt 1 3 .i32 1 37 2 2 (by decide)) ?_
  exact .field (.value (v := .binary [char b]) (header := [24]) (payload := [1, char b])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by simp [Wire.Value.tag]) rfl (by decide))
    (.binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by simp))
    (by change 1 ≤ reader.limits.maxBinaryBytes; decide)) .stop

private theorem schemaIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 1) 4 ((footer.drop 4).take 22)
      [rootSpans, leafSpans 10, leafSpans 18] :=
  .cons (rootIndex d) (by decide)
    (.cons (leafIndex d 10 false) (by decide) (.cons (leafIndex d 18 true) (by decide) .nil))

private def columnBytes (b : Bool) : List UInt8 :=
  [21, typeByte b, 25, 37, 0, 6, 25, 24, 1, char b, 21, 0, 22, 4, 22, 54, 22, 54, 38, if b then 62 else 8, 0]

private theorem columnIndex (d s : Nat) (b : Bool) :
    IndexedFieldsWire .canonical reader.limits (d + 1) 0 s (columnBytes b) (metadataSpans s 1) :=
  .field (shortInt 0 1 .i32 (if b then 6 else 1) 21 (typeByte b) 1 (by cases b <;> decide)) <|
  .field (encodings d) <| .field (singlePath d (char b)) <|
  .field (shortInt 3 4 .i32 0 21 0 1 (by decide)) <|
  .field (shortInt 4 5 .i64 2 22 4 1 (by decide)) <|
  .field (shortInt 5 6 .i64 27 22 54 1 (by decide)) <|
  .field (shortInt 6 7 .i64 27 22 54 1 (by decide)) <|
  .field (shortInt 7 9 .i64 (if b then 31 else 4) 38 (if b then 62 else 8) 2 (by cases b <;> decide)) .stop

private theorem chunksIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 3) 32 ((footer.drop 32).take 50)
      [chunkSpans 32 56, chunkSpans 57 81] :=
  .cons (chunkWire 32 (columnIndex d 35 false) (by decide)) (by decide)
    (.cons (chunkWire 57 (columnIndex d 60 true) (by decide)) (by decide) .nil)

private theorem groupIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 4) 0 30 ((footer.drop 30).take 57) groupSpans := by
  refine .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (chunksIndex d) (by decide)) ?_
  exact .field (shortInt 1 2 .i64 54 22 108 1 (by decide)) (.field (shortInt 2 3 .i64 2 22 4 1 (by decide)) .stop)

private theorem fileIndex : IndexedFieldsWire .canonical reader.limits 31 0 0 footer fileSpans := by
  refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [60])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (schemaIndex 29) (by decide)) ?_
  refine .field (shortInt 2 3 .i64 2 22 4 1 (by decide)) ?_
  exact .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (.cons (groupIndex 25) (by decide) .nil) (by decide)) .stop

private theorem atSpan {α : Type} {spans : List Traversal.Field} {id : Int} {type : ValueType}
    {wire : List UInt8 → α → Prop} {value : α} (s : Nat) (bytes : List UInt8)
    (pos : spans.filter (·.id == id) = [⟨id, .payload type, s, s + bytes.length⟩])
    (data : footer.drop s = bytes ++ footer.drop (s + bytes.length))
    (body : wire bytes value) : FieldAt reader spans id type wire value :=
  ⟨s, bytes, _, pos, by rw [slice]; exact data, body⟩

private theorem text {s : String} {c : UInt8} (eq : (Bytes.mk s.toUTF8).toList = [c]) :
    TextWire reader [1, c] s := by
  simp only [TextWire, eq]
  exact ⟨.binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by simp), by simp [reader]⟩

private theorem rootFields : FlatSchemaFields types reader rootSpans root :=
  .root rfl rfl rfl (atSpan 5 [1, 115] rfl rfl (text (by decide +kernel)))
    (atSpan 8 [4] rfl rfl (.int _ (.last 4 (by decide)) (by decide) (by decide)))

private theorem leafFields (b : Bool) :
    FlatSchemaFields types reader (leafSpans (if b then 18 else 10)) (leaf (field b)) := by
  let s := if b then 18 else 10
  have typed : leaf (field b) = ⟨some (types [name b]).physical, none, some .optional, name b, none⟩ := by
    cases b <;> rfl
  rw [typed]
  refine .leaf true (atSpan (s + 1) [typeByte b] rfl ?_ ?_) rfl
    (atSpan (s + 3) [2] rfl ?_ (.int _ (.last 2 (by decide)) (by decide) (by decide)))
    (atSpan (s + 5) [1, char b] rfl ?_ (text (by cases b <;> decide +kernel))) rfl
  all_goals cases b <;> first
    | rfl
    | exact .int _ (VarintWire.single (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

private theorem columnFields (b : Bool) :
    FlatColumnFields types reader (metadataSpans (if b then 60 else 35) 1) (chunk b).metadata := by
  let s := if b then 60 else 35
  have codes : ListWire reader .i32 (IntWire reader .i32) [37, 0, 6] [0, 3] :=
    ⟨[37], [0, 6], rfl, .short rfl rfl (by decide), encodingWire, by decide⟩
  have path : ListWire reader .binary (TextWire reader) [24, 1, char b] [name b] :=
    ⟨[24], [1, char b], rfl, .short rfl rfl (by simp),
      .cons (text (by cases b <;> decide +kernel)) .nil, by simp [reader]⟩
  refine ⟨by cases b <;> rfl, atSpan (s + 1) [typeByte b] rfl ?_ ?_,
    atSpan (s + 3) [37, 0, 6] rfl ?_ codes, atSpan (s + 7) [24, 1, char b] rfl ?_ path,
    atSpan (s + 11) [0] rfl ?_ ?_, atSpan (s + 13) [4] rfl ?_ ?_,
    atSpan (s + 15) [54] rfl ?_ ?_, atSpan (s + 17) [54] rfl ?_ ?_,
    atSpan (s + 19) [if b then 62 else 8] rfl ?_ ?_, rfl, rfl, rfl, rfl⟩
  all_goals cases b <;> first
    | rfl
    | exact .int _ (VarintWire.single (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

private theorem chunkFields (b : Bool) :
    FlatChunkFields types reader (chunkSpans (if b then 57 else 32) (if b then 81 else 56)) (chunk b) := by
  let s := if b then 57 else 32
  refine ⟨by simp [chunkSpans], .inl rfl, atSpan (s + 1) [0] rfl (by cases b <;> rfl) ?_,
    ?_, rfl, rfl, rfl, rfl⟩
  · change IntWire reader .i64 [0] 0
    exact .int _ (.last 0 (by decide)) (by decide) (by decide)
  · refine ⟨s + 3, columnBytes b, footer.drop (s + 24), 31, metadataSpans (s + 3) 1, ?_, ?_,
      rfl, columnIndex 30 _ b, ?_, ?_⟩
    · cases b <;> rfl
    · rw [slice]; cases b <;> rfl
    · cases b <;> decide
    · cases b
      · exact columnFields false
      · exact columnFields true

private theorem groupFields : FlatGroupFields types reader groupSpans group := by
  refine ⟨?_, atSpan 83 [108] rfl rfl ?_, atSpan 85 [4] rfl rfl ?_, rfl, rfl⟩
  · exact ⟨31, 82, rfl, [44], _, footer.drop 82, _, .short rfl rfl (by decide), by decide,
      chunksIndex 29, .cons (chunkFields false) (.cons (chunkFields true) .nil), by rw [slice]; rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem fileWire : FlatMetadataWire types reader 0 88 metadata := by
  refine ⟨31, footer, [], fileSpans, rfl, fileIndex, by decide, by simp [slice], rfl, ?_⟩
  refine ⟨by simp [fileSpans], atSpan 1 [4] rfl rfl ?_, ?_, atSpan 27 [4] rfl rfl ?_, ?_, rfl⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
  · exact ⟨3, 26, rfl, [60], _, footer.drop 26, _, .short rfl rfl (by decide), by decide, schemaIndex 31,
      .cons rootFields (.cons (leafFields false) (.cons (leafFields true) .nil)), by rw [slice]; rfl, rfl⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
  · exact ⟨29, 87, rfl, [28], _, [0], _, .short rfl rfl (by decide), by decide,
      .cons (groupIndex 27) (by decide) .nil, .cons groupFields .nil, by rw [slice]; rfl, rfl⟩

private theorem validFooter : Footer.FlatTypedValid types 58 2 metadata where
  version := .inr rfl
  depthFits := by decide
  schema := by
    refine ⟨_, _, rfl, rfl, rfl, .inl rfl, rfl, by decide, by decide, ?_⟩
    simp [leaf, field, name, types, Kind.layout, Kind.physical, FlatColumn.Layout.repetition]
  rows := rfl
  groups := by
    intro g mem
    cases List.mem_singleton.mp mem
    refine ⟨by decide, by decide, rfl, ?_⟩
    simp [group, chunk, Footer.ColumnBounds, Footer.OptionalInterval, Footer.DataInterval]

def limits : Int32ByteArrayGroup.Limits :=
  { snapshot := { maxSchemaDepth := 2 }, column := { maxRows := 2, maxPageBytes := 6 }, maxValueBytes := 0 }

private theorem intPage : PageSlots limits source (optionalFrame 4) (.int32 .optional) [some (5 : Int32), none] := by
  refine ⟨?_, by unfold Int32ByteArrayGroup.V2Plain.PageFits; decide⟩
  refine ⟨⟨⟨6, 6⟩, ⟨2, 1, 2, 0, 2⟩, true⟩, rfl, [3, 1], [5, 0, 0, 0], ?_,
    (FlatColumn.Expanded.checkOptional_iff _ _ _ _).mp (by decide +kernel)⟩
  rw [show (FlatColumn.frameBody source (optionalFrame 4)).toList = [3, 1, 5, 0, 0, 0] by decide +kernel]
  exact ⟨1, 2, 0, 2, some true, rfl, by decide, by decide, rfl, [5, 0, 0, 0], rfl, rfl, rfl,
    PageBody.table_admits_identity _⟩

open Int32ByteArrayGroup.V2Plain.ByteArray in
private theorem bytesPage :
    PageSlots limits source (optionalFrame 31) (.byteArray .optional) [none, some Bytes.empty] := by
  refine ⟨?_, by unfold Int32ByteArrayGroup.V2Plain.PageFits; decide, by change ∀ v ∈ [Bytes.empty], v.length ≤ 0; simp⟩
  unfold FrameSlots Sections
  rw [show FlatColumn.frameBody source (optionalFrame 31) =
    FlatColumn.frameBody Int32ByteArrayGroup.V2Plain.ByteArray.Examples.source Examples.frame by decide +kernel]
  exact Examples.witnessed

@[expose] def schema : Scan.Schema String Kind :=
  ⟨2, fun i => if i.val == 1 then ("b", .byteArray .optional) else ("y", .int32 .optional)⟩

private theorem ordinal : ∀ i : Fin schema.width, i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
  decide +kernel

private def columns : Scan.Columns schema WholeFile.Value where
  rowCount := 2
  values
    | ⟨0, _⟩ => [some (5 : Int32), none]
    | ⟨1, _⟩ => [none, some Bytes.empty]
  length_eq := by intro i; rcases ordinal i with rfl | rfl <;> rfl

private theorem groupPages : Group limits source 58 schema group columns := by
  refine ⟨rfl, ?_⟩
  intro i
  rcases ordinal i with rfl | rfl
  · exact ⟨chunk false, ⟨4, 31⟩, [optionalFrame 4], [[some (5 : Int32), none]], rfl, rfl, rfl, by decide +kernel,
      optionalFrames 4 (by decide +kernel) (by decide +kernel), .cons intPage .nil, rfl⟩
  · exact ⟨chunk true, ⟨31, 58⟩, [optionalFrame 31], [[none, some Bytes.empty]], rfl, rfl, rfl, by decide +kernel,
      optionalFrames 31 (by decide +kernel) (by decide +kernel), .cons bytesPage .nil, rfl⟩

/-- Every source and footer span and both columns of this file are independently witnessed. -/
private def mixed : File limits where
  bytes := source
  footer := ⟨58, 146⟩
  metadata := metadata
  types := types
  framed := by constructor <;> decide +kernel
  wire := by
    rw [show Footer.footerLength source = 88 by decide +kernel]
    exact fileWire
  validated := validFooter
  schema := schema
  leaves := by simp [metadata, schema, field, name, List.ofFn_succ]
  groups := [columns]
  ordered := .cons groupPages .nil

theorem mixed_snapshot :
    ∃ s, Snapshot.check (Failure := Unit) limits.snapshot source = .ok s ∧
      s.bytes = source ∧ s.footer = ⟨58, 146⟩ ∧ s.metadata = metadata :=
  Snapshot.check_flat_typed_wire mixed.framed mixed.wire mixed.validated

private theorem chunkFits (b : Bool) :
    Int32ByteArrayGroup.V2Plain.ChunkFits limits.column group (chunk b) :=
  ⟨by decide, by simp [chunk], by simp [chunk], rfl, rfl, by decide +revert, by decide +revert⟩

private theorem noCRC (b : Bool) (frames : List Page.Frame)
    (wire : Page.HeaderWire.ChunkFrames limits.column.framing source
      (Int32ByteArrayGroup.V2Plain.dataSpan (chunk b).metadata) frames) :
    ∀ f ∈ frames, f.value.crc = none := by
  let start := if b then 31 else 4
  have span : Int32ByteArrayGroup.V2Plain.dataSpan (chunk b).metadata = ⟨start, start + 27⟩ := by cases b <;> rfl
  rw [span] at wire
  have framed := optionalFrames (source := source) start
    (by cases b <;> decide +kernel) (by cases b <;> decide +kernel)
  rw [wire.unique framed]
  intro f mem
  cases List.mem_singleton.mp mem
  rfl

/-- Both real bindings and reads share the strict snapshot. At a zero
value-byte limit, the second binary slot is present and the first is null. -/
theorem mixed_read_columns :
    ∃ s, Snapshot.check (Failure := Unit) limits.snapshot source = .ok s ∧
      ∃ y : FlatColumn.Binding s ⟨"y", .int32, .optional⟩,
      ∃ b : FlatColumn.Binding s ⟨"b", .byteArray, .optional⟩,
        FlatColumn.bindColumn s ⟨"y", .int32, .optional⟩ = .ok y ∧ y.columnOrdinal = 0 ∧
        FlatColumn.bindColumn s ⟨"b", .byteArray, .optional⟩ = .ok b ∧ b.columnOrdinal = 1 ∧
        Ordered.Bound.read limits 0 ⟨("y", .int32 .optional), y⟩ = .ok [some (5 : Int32), none] ∧
        Ordered.Bound.read limits 0 ⟨("b", .byteArray .optional), b⟩ = .ok [none, some Bytes.empty] := by
  obtain ⟨s, checked, bind⟩ := mixed.read_columns
  obtain ⟨y, bindY, posY, readY⟩ := bind ⟨0, by decide⟩
  obtain ⟨b, bindB, posB, readB⟩ := bind ⟨1, by decide⟩
  exact ⟨s, checked, y, b, bindY, posY, bindB, posB,
    readY 0 (by decide) group (chunk false) rfl rfl (chunkFits false) (noCRC false),
    readB 0 (by decide) group (chunk true) rfl rfl (chunkFits true) (noCRC true)⟩

/-- At the fixture's parsing limits, every independent derivation has
these same two fields and ordered projections, including present empty bytes. -/
theorem mixed_unique :
    ∃ rows : Scan.Table schema WholeFile.Value,
      (∀ table, V2Plain.valid limits.snapshot limits.column.framing source table ↔ table = ⟨schema, rows⟩) ∧
      rows.map (· ⟨0, by decide⟩) = [some (5 : Int32), none] ∧
      rows.map (· ⟨1, by decide⟩) = [none, some Bytes.empty] := by
  refine ⟨mixed.denote.rows, mixed.valid_iff, ?_, ?_⟩
  · exact mixed.project ⟨0, by decide⟩
  · exact mixed.project ⟨1, by decide⟩

/-- The table in the existing relation observes the INT32 and BYTE_ARRAY
columns in order, with distinct null and present-empty cells. -/
theorem mixed_table :
    ∃ rows : Scan.Table schema WholeFile.Value, Ordered.valid source ⟨schema, rows⟩ ∧
      rows.map (· ⟨0, by decide⟩) = [some (5 : Int32), none] ∧
      rows.map (· ⟨1, by decide⟩) = [none, some Bytes.empty] := by
  obtain ⟨rows, unique, slots⟩ := mixed_unique
  exact ⟨rows, valid_ordered ((unique _).mpr rfl), slots⟩

/-- Keep the original name, ordinal and extent. Change only the
BYTE_ARRAY chunk's physical type to INT32. -/
def mistyped : Footer.Metadata :=
  let wrong := { chunk true with metadata.physicalType := .int32 }
  { metadata with rowGroups := [{ group with columns := [chunk false, wrong] }] }

theorem wrong_physical : Footer.validate 58 2 mistyped = .error .columns := by
  have leaves := Footer.schemaLeaves_flat_typed validFooter.schema validFooter.depthFits
  simp only [Footer.validate, mistyped, leaves]
  decide +kernel

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples
