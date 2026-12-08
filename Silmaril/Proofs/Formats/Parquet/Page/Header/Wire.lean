module

public import Silmaril.Formats.Parquet.Page.Header.Wire.Defs
import all Silmaril.Formats.Parquet.Page.Header.Defs
import Silmaril.Formats.ThriftCompact.Wire.Thms
import Silmaril.Formats.ThriftCompact.Thms
import Init.Omega

namespace Silmaril.Proofs.Formats.Parquet.Page.HeaderWire

open Silmaril.Formats Silmaril.Formats.ThriftCompact Silmaril.Formats.ThriftCompact.Wire
open Silmaril.Formats.Parquet.Page Silmaril.Formats.Parquet.Page.HeaderWire
open Traversal (Reader Field)

private theorem spans_filter {mode : VarintMode} {source : List UInt8} {bound : Nat}
    (keep : Int → Bool) :
    ∀ {fields : List (Int × Value)} {spans : List Field},
      SpansHold mode source bound fields spans →
      SpansHold mode source bound (fields.filter fun field => keep field.1)
        (spans.filter fun span => keep span.id)
  | [], [], _ => trivial
  | field :: fields, span :: spans, ⟨head, rest⟩ => by
    have tail := spans_filter keep rest
    by_cases kept : keep field.1 = true
    · have : keep span.id = true := by rw [head.1]; exact kept
      simp only [List.filter_cons, kept, this, ite_true]
      exact ⟨head, tail⟩
    · have : ¬ keep span.id = true := by rw [head.1]; exact kept
      simp only [List.filter_cons, kept, this, ite_false, Bool.false_eq_true]
      exact tail

private theorem filter_single {fields : List (Int × Value)} {id : Int} {value : Value}
    (single : values fields id = [value]) :
    (fields.filter fun field => field.1 == id) = [(id, value)] := by
  unfold values at single
  obtain ⟨⟨key, v⟩, filtered, rfl⟩ := List.map_eq_singleton_iff.mp single
  have mem : (key, v) ∈ fields.filter (fun field => field.1 == id) := by
    rw [filtered]; simp
  have key_eq : key = id := by simpa using (List.mem_filter.mp mem).2
  rw [filtered, key_eq]

private theorem spansHold_nil {mode : VarintMode} {source : List UInt8} {bound : Nat}
    {spans : List Field} (hold : SpansHold mode source bound [] spans) : spans = [] := by
  cases spans with
  | nil => rfl
  | cons => exact hold.elim

private theorem spansHold_single {mode : VarintMode} {source : List UInt8} {bound : Nat}
    {field : Int × Value} {spans : List Field} (hold : SpansHold mode source bound [field] spans) :
    ∃ span, spans = [span] ∧ SpanHolds mode source bound field span := by
  match spans, hold with
  | [span], ⟨holds, _⟩ => exact ⟨span, rfl, holds⟩
  | [], hold => exact hold.elim
  | _ :: _ :: _, ⟨_, rest⟩ => exact rest.elim

private theorem spans_single {mode : VarintMode} {source : List UInt8} {bound : Nat}
    {fields : List (Int × Value)} {spans : List Field} (hold : SpansHold mode source bound fields spans)
    {id : Int} {value : Value} (single : values fields id = [value]) :
    ∃ span, (spans.filter fun span => span.id == id) = [span] ∧
      SpanHolds mode source bound (id, value) span := by
  have filtered := spans_filter (fun key => key == id) hold
  rw [filter_single single] at filtered
  exact spansHold_single filtered

private theorem spans_none {mode : VarintMode} {source : List UInt8} {bound : Nat}
    {fields : List (Int × Value)} {spans : List Field} (hold : SpansHold mode source bound fields spans)
    {id : Int} (none : values fields id = []) :
    (spans.filter fun span => span.id == id) = [] := by
  have filtered := spans_filter (fun key => key == id) hold
  have empty : (fields.filter fun field => field.1 == id) = [] := by
    simpa [values] using none
  rw [empty] at filtered
  exact spansHold_nil filtered

private theorem field_single {mode : VarintMode} {source : List UInt8} {bound : Nat}
    {fields : List (Int × Value)} {spans : List Field} (hold : SpansHold mode source bound fields spans)
    {id : Int} {value : Value} (single : values fields id = [value]) :
    ∃ span, field? spans id = .ok (some span) ∧ SpanHolds mode source bound (id, value) span := by
  obtain ⟨span, filtered, holds⟩ := spans_single hold single
  exact ⟨span, by simp [field?, filtered], holds⟩

private theorem field_none {mode : VarintMode} {source : List UInt8} {bound : Nat}
    {fields : List (Int × Value)} {spans : List Field} (hold : SpansHold mode source bound fields spans)
    {id : Int} (absent : values fields id = []) : field? spans id = .ok none := by
  simp [field?, spans_none hold absent]

private theorem integer_holds {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {bound : Nat} {span : Field} {id value : Int}
    (holds : SpanHolds mode reader.source.toList bound (id, .int .i32 value) span) :
    integer reader span = .ok value := by
  obtain ⟨_, typed, payload, wire, ⟨suffix, after⟩, stop, _⟩ := holds
  cases wire with
  | int _ varint short range =>
    have read : readSigned .i32 reader.mode reader.source span.start =
        .ok (value, span.start + payload.length) :=
      readSigned_ok_iff.mpr ⟨range, payload, suffix, after.symm, hmode ▸ varint, short, rfl⟩
    simp [integer, typed, Value.fieldType, read, stop, Except.mapError, bind, Except.bind, pure,
      Except.pure]

private theorem integerAt_holds {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {bound : Nat} {fields : List (Int × Value)} {spans : List Field}
    (hold : SpansHold mode reader.source.toList bound fields spans) {id value : Int}
    (at_ : IntAt fields id value) : integerAt reader spans id = .ok value := by
  obtain ⟨span, found, holds⟩ := field_single hold at_
  simp [integerAt, requireField, found, integer_holds hmode holds, bind, Except.bind, pure,
    Except.pure]

private theorem countAt_holds {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {bound : Nat} {fields : List (Int × Value)} {spans : List Field}
    (hold : SpansHold mode reader.source.toList bound fields spans) {id : Int} {count : Nat}
    (at_ : CountAt fields id count) : countAt reader spans id = .ok count := by
  simp [countAt, integerAt_holds hmode hold at_, bind, Except.bind, pure, Except.pure]

private theorem boolAt_holds {mode : VarintMode} {reader : Reader} {bound : Nat}
    {fields : List (Int × Value)} {spans : List Field}
    (hold : SpansHold mode reader.source.toList bound fields spans) {id : Int} {flag : Bool}
    (at_ : values fields id = [.bool flag]) : boolAt spans id = .ok (some flag) := by
  obtain ⟨span, found, holds⟩ := field_single hold at_
  simp [boolAt, found, holds.2.1, Value.fieldType, bind, Except.bind, pure, Except.pure]

private theorem boolAt_none {mode : VarintMode} {reader : Reader} {bound : Nat}
    {fields : List (Int × Value)} {spans : List Field}
    (hold : SpansHold mode reader.source.toList bound fields spans) {id : Int}
    (absent : values fields id = []) : boolAt spans id = .ok none := by
  simp [boolAt, field_none hold absent, bind, Except.bind, pure, Except.pure]

private theorem detail_holds {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {bound : Nat} {span : Field} {id : Int} {inner : List (Int × Value)}
    (holds : SpanHolds mode reader.source.toList bound (id, .struct inner) span)
    (fits : Fits reader.limits inner) :
    ∃ spans, detail reader span = .ok spans ∧
      SpansHold mode reader.source.toList span.stop inner spans := by
  obtain ⟨_, typed, payload, wire, ⟨suffix, after⟩, stop, _⟩ := holds
  cases wire with
  | struct wire =>
    obtain ⟨spans, read, related⟩ := readStruct_wire hmode wire fits after.symm
    refine ⟨spans, ?_, stop ▸ related⟩
    simp [detail, typed, Value.fieldType, read, stop, Except.mapError, bind, Except.bind, pure,
      Except.pure]

private theorem dataV2_holds {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {bound : Nat} {fields : List (Int × Value)} {spans : List Field}
    (hold : SpansHold mode reader.source.toList bound fields spans)
    {compressed uncompressed : Nat} {data : DataV2}
    (holds : DataV2Fields fields compressed uncompressed data) :
    dataV2 reader spans compressed uncompressed = .ok data := by
  obtain ⟨values, nulls, rows, counts, encoding, definition, repetition, flag, lengths⟩ := holds
  have countsOk : ¬ (data.numValues < data.numNulls ∨ data.numValues < data.numRows) := by omega
  obtain ⟨l1, l2, l3⟩ := lengths
  simp only [dataV2, countAt_holds hmode hold values, countAt_holds hmode hold nulls,
    countAt_holds hmode hold rows, integerAt_holds hmode hold encoding,
    countAt_holds hmode hold definition, countAt_holds hmode hold repetition, bind, Except.bind,
    pure, Except.pure]
  have c1 : ¬ data.numValues < data.numNulls := by omega
  have c2 : ¬ data.numValues < data.numRows := by omega
  have c3 : ¬ compressed < data.definitionBytes + data.repetitionBytes := by omega
  have c4 : ¬ uncompressed < data.definitionBytes + data.repetitionBytes := by omega
  rcases flag with ⟨absent, isTrue⟩ | present
  · simp [boolAt_none hold absent, c1, c2, c3, c4]
    rw [← isTrue]
  · simp [boolAt_holds hold present, c1, c2, c3, c4]
    cases h : data.isCompressed <;> simp_all

private theorem absent_ne {fields : List (Int × Value)} {id : Int} (absent : values fields id = [])
    {field : Int × Value} (mem : field ∈ fields) : field.1 ≠ id := by
  intro same
  have : field ∈ fields.filter (fun field => field.1 == id) := List.mem_filter.mpr ⟨mem, by simp [same]⟩
  rw [List.map_eq_nil_iff.mp absent] at this
  simp at this

private theorem fieldsFit_mem {limits : Traversal.Limits} {depth : Nat} :
    ∀ {fields : List (Int × Value)}, FieldsFit limits depth fields →
      ∀ {field : Int × Value}, field ∈ fields → Value.Fits limits depth field.2
  | [], _, _, mem => by simp at mem
  | _ :: _, ⟨head, rest⟩, _, mem => by
    rcases List.mem_cons.mp mem with rfl | tail
    · exact head
    · exact fieldsFit_mem rest tail

private theorem nested_fits {limits : Traversal.Limits} {fields : List (Int × Value)}
    (fits : Fits limits fields) {id : Int} {inner : List (Int × Value)}
    (single : values fields id = [.struct inner]) : Fits limits inner := by
  unfold Fits at fits ⊢
  have mem : (id, Value.struct inner) ∈ fields :=
    (List.mem_filter.mp (by rw [filter_single single]; simp :
      (id, Value.struct inner) ∈ fields.filter fun field => field.1 == id)).1
  cases depth : limits.maxDepth with
  | zero => rw [depth] at fits; exact fits.elim
  | succ depth' =>
    rw [depth] at fits
    exact Value.Fits.mono (fieldsFit_mem fits.2 mem) (Nat.le_succ _)

private theorem project_holds {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {bound : Nat} {fields : List (Int × Value)} {spans : List Field}
    (hold : SpansHold mode reader.source.toList bound fields spans)
    (fits : Fits reader.limits fields) {header : Header} (holds : HeaderV2Fields fields header) :
    project reader spans = .ok header := by
  obtain ⟨code, uncompressed, compressed, crcField, ⟨no5, no6, no7⟩,
    ⟨inner, data, single8, kind, dataFields⟩⟩ := holds
  have knownFields : (fields.filter fun field => 5 ≤ field.1 && field.1 ≤ 8) =
      [(8, .struct inner)] := by
    rw [← filter_single single8]
    apply List.filter_congr
    intro field mem
    have := absent_ne no5 mem
    have := absent_ne no6 mem
    have := absent_ne no7 mem
    by_cases is8 : field.1 = 8
    · simp [is8]
    · have outside : ¬ (5 ≤ field.1 ∧ field.1 ≤ 8) := by omega
      have ne8 : (field.1 == 8) = false := by simpa using is8
      rw [ne8]
      simpa using outside
  have known := spans_filter (fun id => 5 ≤ id && id ≤ 8) hold
  simp only [knownFields] at known
  obtain ⟨span8, knownSpans, holds8⟩ := spansHold_single known
  obtain ⟨innerSpans, detailRead, innerHold⟩ := detail_holds hmode holds8
    (nested_fits fits single8)
  have crcRead : ∃ crc, field? spans 4 = .ok crc ∧
      Option.mapM (fun field => UInt32.ofInt <$> integer reader field) crc = .ok header.crc := by
    rcases crcField with ⟨absent, noCrc⟩ | ⟨crc, present, someCrc⟩
    · exact ⟨none, field_none hold absent, by simp [noCrc, pure, Except.pure]⟩
    · obtain ⟨span, found, holds⟩ := field_single hold present
      exact ⟨.some span, found, by
        simp [integer_holds hmode holds, someCrc, Functor.map, Except.map]⟩
  obtain ⟨crc, crcFound, crcMapped⟩ := crcRead
  have expect : project.expectDetail
      (spans.filter fun span => decide (5 ≤ span.id) && decide (span.id ≤ 8)) 8 3 = .ok span8 := by
    rw [knownSpans]
    simp [project.expectDetail, requireField, field?, holds8.1, bind, Except.bind, pure,
      Except.pure]
  simp only [project, integerAt_holds hmode hold code, countAt_holds hmode hold uncompressed,
    countAt_holds hmode hold compressed, bind, Except.bind, pure, Except.pure]
  simp only [Functor.map, Except.map] at crcMapped
  simp only [crcFound, crcMapped, expect, detailRead,
    dataV2_holds hmode innerHold dataFields, Functor.map, Except.map]
  rw [← kind]

private theorem spansHold_prefix {mode : VarintMode} {bytes rest : List UInt8} {bound : Nat}
    (bounded : bound ≤ bytes.length) :
    ∀ {fields : List (Int × Value)} {spans : List Field},
      SpansHold mode (bytes ++ rest) bound fields spans → SpansHold mode bytes bound fields spans
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨id, typed, payload, wire, pre, stop, inside⟩, tail⟩ => by
    refine ⟨⟨id, typed, payload, wire, ?_, stop, inside⟩, spansHold_prefix bounded tail⟩
    rw [List.drop_append_of_le_length (by omega)] at pre
    exact List.prefix_of_prefix_length_le pre (List.prefix_append _ _)
      (by rw [List.length_drop]; omega)

private theorem fieldsWire_nonempty {mode : VarintMode} {previous : Int} {bytes : List UInt8}
    {fields : List (Int × Value)} (wire : FieldsWire mode previous bytes fields) :
    0 < bytes.length := by
  match wire with
  | .stop _ => simp
  | .field _ _ rest =>
    have := fieldsWire_nonempty rest
    simp
    omega

public theorem readHeaderPrefix_wire {limits : HeaderLimits} {bytes rest : List UInt8}
    {header : Header} (wire : HeaderV2Wire limits bytes header) :
    readHeaderPrefix limits (Bytes.ofList (bytes ++ rest)) = .ok (header, bytes.length) := by
  obtain ⟨fields, fieldsWire, fits, holds⟩ := wire
  let reader : Reader := ⟨Bytes.ofList (bytes ++ rest), limits.compact, limits.varintMode⟩
  obtain ⟨spans, read, related⟩ := readStruct_wire (reader := reader) rfl fieldsWire fits
    (offset := 0) (suffix := rest) (by simp [reader])
  simp only [Nat.zero_add] at read related
  have consumed : (⟨(Bytes.ofList (bytes ++ rest)).data.extract 0 bytes.length⟩ : Bytes) =
      Bytes.ofList bytes := by
    apply Bytes.ext
    simp only [Bytes.toList, ByteArray.data_extract, Array.toList_extract]
    change List.take bytes.length (Bytes.ofList (bytes ++ rest)).toList = (Bytes.ofList bytes).toList
    simp
  have nonempty := fieldsWire_nonempty fieldsWire
  have projected := project_holds (reader := { reader with source := Bytes.ofList bytes }) rfl
    (spansHold_prefix (Nat.le_refl _) (by simpa [reader] using related)) fits holds
  have read' : Traversal.readStruct
      ⟨Bytes.ofList (bytes ++ rest), limits.compact, limits.varintMode⟩ 0 =
        .ok (spans, bytes.length) := read
  have notZero : bytes.length ≠ 0 := by omega
  have within : ¬ (Bytes.ofList (bytes ++ rest)).length < bytes.length := by simp
  simp only [readHeaderPrefix, read', Except.mapError, bind, Except.bind, pure, Except.pure,
    notZero, within, or_self, ite_false, consumed]
  simp only [reader] at projected
  rw [projected]

public theorem wire_unique {limits : HeaderLimits} {bytes bytes' rest rest' : List UInt8}
    {header header' : Header} (wire : HeaderV2Wire limits bytes header)
    (wire' : HeaderV2Wire limits bytes' header') (same : bytes ++ rest = bytes' ++ rest') :
    bytes = bytes' ∧ header = header' := by
  have read := readHeaderPrefix_wire (rest := rest) wire
  rw [same, readHeaderPrefix_wire wire'] at read
  obtain ⟨headers, lengths⟩ := Prod.mk.inj (Except.ok.inj read)
  exact ⟨(List.append_inj same lengths.symm).1, headers.symm⟩

end Silmaril.Proofs.Formats.Parquet.Page.HeaderWire
