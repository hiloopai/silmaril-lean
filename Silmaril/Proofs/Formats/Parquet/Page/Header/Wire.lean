module

public import Silmaril.Formats.Parquet.Page.Header.Wire.Defs
public import Silmaril.Formats.ThriftCompact.Wire.Converse.Defs
import all Silmaril.Formats.Parquet.Page.Header.Defs
import Silmaril.Formats.ThriftCompact.Wire.Thms
import Silmaril.Formats.ThriftCompact.Wire.Converse.Thms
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

/-! Converse: the checked reader's V2 headers are in the relation on the
admitted grammar. -/

private theorem spansHold_nil_right {mode : VarintMode} {source : List UInt8} {bound : Nat}
    {fields : List (Int × Value)} (hold : SpansHold mode source bound fields []) : fields = [] := by
  cases fields with
  | nil => rfl
  | cons => exact hold.elim

private theorem spansHold_single_right {mode : VarintMode} {source : List UInt8} {bound : Nat}
    {fields : List (Int × Value)} {span : Field} (hold : SpansHold mode source bound fields [span]) :
    ∃ field, fields = [field] ∧ SpanHolds mode source bound field span := by
  match fields, hold with
  | [field], ⟨holds, _⟩ => exact ⟨field, rfl, holds⟩
  | [], hold => exact hold.elim
  | _ :: _ :: _, ⟨_, rest⟩ => exact rest.elim

private theorem field_some_inv {mode : VarintMode} {source : List UInt8} {bound : Nat}
    {fields : List (Int × Value)} {spans : List Field}
    (hold : SpansHold mode source bound fields spans) {id : Int} {span : Field}
    (found : field? spans id = .ok (some span)) :
    ∃ value, values fields id = [value] ∧ SpanHolds mode source bound (id, value) span := by
  have filtered := spans_filter (fun key => key == id) hold
  unfold field? at found
  split at found
  · cases found
  · rename_i only filteredSpans
    cases found
    rw [filteredSpans] at filtered
    obtain ⟨field, filteredFields, holds⟩ := spansHold_single_right filtered
    · have mem : field ∈ fields.filter (fun field => field.1 == id) := by
        rw [filteredFields]; simp
      have key : field.1 = id := by simpa using (List.mem_filter.mp mem).2
      obtain ⟨key', value⟩ := field
      simp only at key
      subst key
      exact ⟨value, by simp [values, filteredFields], holds⟩
  · cases found

private theorem field_none_inv {mode : VarintMode} {source : List UInt8} {bound : Nat}
    {fields : List (Int × Value)} {spans : List Field}
    (hold : SpansHold mode source bound fields spans) {id : Int}
    (found : field? spans id = .ok none) : values fields id = [] := by
  have filtered := spans_filter (fun key => key == id) hold
  unfold field? at found
  split at found
  · rename_i empty
    rw [empty] at filtered
    simp [values, spansHold_nil_right filtered]
  · cases found
  · cases found

private theorem fieldType_i32 {value : Value} (typed : value.fieldType = .payload .i32) :
    ∃ x, value = .int .i32 x := by
  rcases value with (_ | _) | ⟨(_ | _ | _), x⟩ | _ | _ <;> simp_all [Value.fieldType]

private theorem fieldType_bool {value : Value} {flag : Bool} (typed : value.fieldType = .bool flag) :
    value = .bool flag := by
  rcases value with (_ | _) | ⟨(_ | _ | _), x⟩ | _ | _ <;> simp_all [Value.fieldType]

private theorem fieldType_struct {value : Value} (typed : value.fieldType = .payload .struct) :
    ∃ inner, value = .struct inner := by
  rcases value with (_ | _) | ⟨(_ | _ | _), x⟩ | _ | _ <;> simp_all [Value.fieldType]

private theorem integer_inv {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {bound : Nat} {span : Field} {id x : Int} {value : Value}
    (holds : SpanHolds mode reader.source.toList bound (id, value) span)
    (read : integer reader span = .ok x) : value = .int .i32 x := by
  by_cases typed : span.type = .payload .i32
  · obtain ⟨y, rfl⟩ := fieldType_i32 (holds.2.1 ▸ typed)
    rw [integer_holds hmode holds] at read
    cases read
    rfl
  · simp [integer, typed, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at read

private theorem integerAt_inv {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {bound : Nat} {fields : List (Int × Value)} {spans : List Field}
    (hold : SpansHold mode reader.source.toList bound fields spans) {id x : Int}
    (read : integerAt reader spans id = .ok x) : IntAt fields id x := by
  unfold integerAt requireField at read
  cases found : field? spans id with
  | error e => simp [found, bind, Except.bind] at read
  | ok result =>
    cases result with
    | none => simp [found, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at read
    | some span =>
      simp [found, bind, Except.bind, pure, Except.pure] at read
      obtain ⟨value, single, holds⟩ := field_some_inv hold found
      rw [IntAt, single, integer_inv hmode holds read]

private theorem countAt_inv {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {bound : Nat} {fields : List (Int × Value)} {spans : List Field}
    (hold : SpansHold mode reader.source.toList bound fields spans) {id : Int} {count : Nat}
    (read : countAt reader spans id = .ok count) : CountAt fields id count := by
  unfold countAt at read
  cases found : integerAt reader spans id with
  | error e => simp [found, bind, Except.bind] at read
  | ok x =>
    by_cases negative : x < 0
    · simp [found, negative, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at read
    · simp [found, negative, bind, Except.bind, pure, Except.pure] at read
      have := integerAt_inv hmode hold found
      rw [CountAt, ← read, Int.toNat_of_nonneg (by omega)]
      exact this

private theorem boolAt_inv {mode : VarintMode} {source : List UInt8} {bound : Nat}
    {fields : List (Int × Value)} {spans : List Field}
    (hold : SpansHold mode source bound fields spans) {id : Int} {flag : Option Bool}
    (read : boolAt spans id = .ok flag) :
    (flag = none ∧ values fields id = []) ∨ ∃ b, flag = some b ∧ values fields id = [.bool b] := by
  unfold boolAt at read
  cases found : field? spans id with
  | error e => simp [found, bind, Except.bind] at read
  | ok result =>
    cases result with
    | none =>
      simp [found, bind, Except.bind, pure, Except.pure] at read
      exact .inl ⟨read.symm, field_none_inv hold found⟩
    | some span =>
      obtain ⟨value, single, holds⟩ := field_some_inv hold found
      cases typed : span.type with
      | bool b =>
        simp [found, typed, bind, Except.bind, pure, Except.pure] at read
        have isBool : value = .bool b := fieldType_bool (holds.2.1.symm.trans typed)
        rw [isBool] at single
        exact .inr ⟨b, read.symm, single⟩
      | payload t =>
        simp [found, typed, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at read

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem guard_ok {ε : Type} {c : Prop} [Decidable c] {e : ε} {u : PUnit}
    (h : (if c then throw e else pure PUnit.unit : Except ε PUnit) = .ok u) : ¬ c := by
  intro hc
  simp [hc, throw, throwThe, MonadExceptOf.throw] at h

private theorem detail_inv {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {bound : Nat} {span : Field} {id : Int} {value : Value}
    (holds : SpanHolds mode reader.source.toList bound (id, value) span)
    (fits : ∀ inner, value = .struct inner → Fits reader.limits inner)
    {innerSpans : List Field} (read : detail reader span = .ok innerSpans) :
    ∃ inner, value = .struct inner ∧
      SpansHold mode reader.source.toList span.stop inner innerSpans := by
  by_cases typed : span.type = .payload .struct
  · obtain ⟨inner, rfl⟩ := fieldType_struct (holds.2.1.symm.trans typed)
    obtain ⟨spans', read', hold'⟩ := detail_holds hmode holds (fits inner rfl)
    rw [read'] at read
    cases read
    exact ⟨inner, rfl, hold'⟩
  · simp [detail, typed, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at read

private theorem dataV2_inv {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {bound : Nat} {fields : List (Int × Value)} {spans : List Field}
    (hold : SpansHold mode reader.source.toList bound fields spans)
    {compressed uncompressed : Nat} {data : DataV2}
    (read : dataV2 reader spans compressed uncompressed = .ok data) :
    DataV2Fields fields compressed uncompressed data := by
  unfold dataV2 at read
  obtain ⟨numValues, valuesRead, read⟩ := bind_ok read
  obtain ⟨nulls, nullsRead, read⟩ := bind_ok read
  obtain ⟨rows, rowsRead, read⟩ := bind_ok read
  dsimp only at read
  split at read
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at read
  rename_i countsOk
  obtain ⟨encoding, encodingRead, read⟩ := bind_ok read
  obtain ⟨definition, definitionRead, read⟩ := bind_ok read
  obtain ⟨repetition, repetitionRead, read⟩ := bind_ok read
  obtain ⟨flag, flagRead, read⟩ := bind_ok read
  split at read
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at read
  rename_i lengthsOk
  simp only [pure, Except.pure, Except.ok.injEq] at read
  subst read
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at countsOk
  refine ⟨countAt_inv hmode hold valuesRead, countAt_inv hmode hold nullsRead,
    countAt_inv hmode hold rowsRead, by simp; omega, integerAt_inv hmode hold encodingRead,
    countAt_inv hmode hold definitionRead, countAt_inv hmode hold repetitionRead, ?_, ?_⟩
  · rcases boolAt_inv hold flagRead with ⟨rfl, absent⟩ | ⟨b, rfl, present⟩
    · exact .inl ⟨absent, rfl⟩
    · exact .inr present
  · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
      bne_iff_ne, ne_eq, not_or, not_and, Decidable.not_not] at lengthsOk
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
    intro flagFalse
    exact lengthsOk.2 (by simpa using flagFalse)

private theorem map_ok {ε α β : Type} {f : α → β} {x : Except ε α} {y : β}
    (h : f <$> x = .ok y) : ∃ a, x = .ok a ∧ y = f a := by
  cases x with
  | error e => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

private theorem values_restrict (fields : List (Int × Value)) (keep : Int → Bool) {id : Int}
    (kept : keep id = true) :
    values fields id = values (fields.filter fun field => keep field.1) id := by
  unfold values
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro field _
  by_cases same : field.1 = id
  · simp [same, kept]
  · simp [same]

private theorem expect_inv {details : List Field} {code : Int} {span : Field}
    (read : project.expectDetail details 8 code = .ok span) : details = [span] ∧ span.id = 8 := by
  unfold project.expectDetail requireField at read
  obtain ⟨found, foundRead, read⟩ := bind_ok read
  obtain ⟨field, fieldRead, rest⟩ := bind_ok foundRead
  cases field with
  | none => simp [throw, throwThe, MonadExceptOf.throw] at rest
  | some field =>
    simp only [pure, Except.pure, Except.ok.injEq] at rest
    subst rest
    dsimp only at read
    split at read
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at read
    rename_i one
    simp only [pure, Except.pure, Except.ok.injEq] at read
    subst read
    simp only [ne_eq, Decidable.not_not] at one
    match details, one with
    | [only], _ =>
      unfold field? at fieldRead
      by_cases same : only.id = 8
      · simp [same] at fieldRead
        exact ⟨by rw [fieldRead], fieldRead ▸ same⟩
      · simp [same] at fieldRead

private theorem project_inv {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {bound : Nat} {fields : List (Int × Value)} {spans : List Field}
    (hold : SpansHold mode reader.source.toList bound fields spans)
    (fits : Fits reader.limits fields) {header : Header}
    (read : project reader spans = .ok header) {data : DataV2} (kind : header.kind = .dataV2 data) :
    HeaderV2Fields fields header := by
  unfold project at read
  obtain ⟨code, codeRead, read⟩ := bind_ok read
  obtain ⟨uncompressed, uncompressedRead, read⟩ := bind_ok read
  obtain ⟨compressed, compressedRead, read⟩ := bind_ok read
  obtain ⟨crcSpan, crcFound, read⟩ := bind_ok read
  obtain ⟨crc, crcRead, read⟩ := bind_ok read
  dsimp only at read
  split at read
  · obtain ⟨_, _, read⟩ := bind_ok read
    obtain ⟨_, _, read⟩ := bind_ok read
    obtain ⟨_, kindRead, read⟩ := bind_ok read
    obtain ⟨_, _, rfl⟩ := map_ok kindRead
    simp only [pure, Except.pure, Except.ok.injEq] at read
    subst read
    cases kind
  · obtain ⟨_, _, read⟩ := bind_ok read
    obtain ⟨_, _, read⟩ := bind_ok read
    simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at read
    subst read
    cases kind
  · obtain ⟨_, _, read⟩ := bind_ok read
    obtain ⟨_, _, read⟩ := bind_ok read
    obtain ⟨_, kindRead, read⟩ := bind_ok read
    obtain ⟨_, _, rfl⟩ := map_ok kindRead
    simp only [pure, Except.pure, Except.ok.injEq] at read
    subst read
    cases kind
  · rename_i three
    obtain ⟨span8, expectRead, read⟩ := bind_ok read
    obtain ⟨innerSpans, detailRead, read⟩ := bind_ok read
    obtain ⟨_, kindRead, read⟩ := bind_ok read
    obtain ⟨found, dataRead, rfl⟩ := map_ok kindRead
    simp only [pure, Except.pure, Except.ok.injEq] at read
    subst read
    simp only at kind
    obtain ⟨knownSpans, span8Id⟩ := expect_inv expectRead
    have known := spans_filter (fun id => 5 ≤ id && id ≤ 8) hold
    rw [knownSpans] at known
    obtain ⟨⟨id8, value8⟩, knownFields, holds8⟩ := spansHold_single_right known
    have id8Eq : id8 = 8 := holds8.1.symm.trans span8Id
    subst id8Eq
    have restrict (id : Int) (kept : 5 ≤ id ∧ id ≤ 8) :
        values fields id = values [(8, value8)] id := by
      rw [values_restrict fields (fun id => 5 ≤ id && id ≤ 8) (by simpa using kept), knownFields]
    have values8 : values fields 8 = [value8] := by rw [restrict 8 (by decide)]; rfl
    obtain ⟨inner, rfl, innerHold⟩ := detail_inv hmode holds8
      (fun inner same => nested_fits fits (same ▸ values8)) detailRead
    refine ⟨integerAt_inv hmode hold codeRead, countAt_inv hmode hold uncompressedRead,
      countAt_inv hmode hold compressedRead, ?_, ⟨by rw [restrict 5 (by decide)]; rfl,
        by rw [restrict 6 (by decide)]; rfl, by rw [restrict 7 (by decide)]; rfl⟩,
      ⟨inner, found, values8, rfl, dataV2_inv hmode innerHold dataRead⟩⟩
    cases crcSpan with
    | none =>
      simp only [Option.mapM, pure, Except.pure, Except.ok.injEq] at crcRead
      exact .inl ⟨field_none_inv hold crcFound, crcRead.symm⟩
    | some span =>
      obtain ⟨value, single, holds⟩ := field_some_inv hold crcFound
      obtain ⟨x, mapped, rest⟩ := bind_ok crcRead
      obtain ⟨y, integerRead, rfl⟩ := map_ok mapped
      simp only [Except.ok.injEq] at rest
      subst rest
      exact .inr ⟨y, by rw [single, integer_inv hmode holds integerRead], rfl⟩
  · split at read
    · simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at read
      subst read
      cases kind
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at read

private theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {y : α}
    (h : x.mapError f = .ok y) : x = .ok y := by
  cases x with
  | error e => cases h
  | ok a => cases h; rfl

public theorem readHeaderPrefix_converse {limits : HeaderLimits} {window : Bytes}
    {header : Header} {consumed : Nat} {data : DataV2}
    (read : readHeaderPrefix limits window = .ok (header, consumed))
    (kind : header.kind = .dataV2 data)
    (supported : ¬ ReachesUnsupported limits.varintMode 0 window.toList) :
    ∃ bytes rest, window.toList = bytes ++ rest ∧ consumed = bytes.length ∧
      HeaderV2Wire limits bytes header := by
  unfold readHeaderPrefix at read
  obtain ⟨⟨spans, next⟩, structRead, read⟩ := bind_ok read
  have structRead := mapError_ok structRead
  obtain ⟨bytes, suffix, fields, dropped, nextEq, wire, fits, hold⟩ :=
    readStruct_converse structRead (by simpa using supported)
  simp only [List.drop_zero, Nat.zero_add] at dropped nextEq
  subst nextEq
  dsimp only at read
  split at read
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at read
  obtain ⟨projected, projectRead, read⟩ := bind_ok read
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at read
  obtain ⟨rfl, rfl⟩ := read
  have consumedBytes : (⟨window.data.extract 0 bytes.length⟩ : Bytes) = Bytes.ofList bytes := by
    apply Bytes.ext
    simp only [Bytes.toList, ByteArray.data_extract, Array.toList_extract]
    change List.extract window.toList 0 bytes.length = (Bytes.ofList bytes).toList
    rw [dropped, Bytes.toList_ofList, List.extract_eq_take_drop]
    simp
  rw [consumedBytes] at projectRead
  have hold' : SpansHold limits.varintMode (Bytes.ofList bytes).toList bytes.length fields spans := by
    rw [Bytes.toList_ofList]
    exact spansHold_prefix (Nat.le_refl _) (dropped ▸ hold)
  exact ⟨bytes, suffix, dropped, rfl, fields, wire, fits,
    project_inv (reader := ⟨Bytes.ofList bytes, limits.compact, limits.varintMode⟩) rfl hold'
      fits projectRead kind⟩

end Silmaril.Proofs.Formats.Parquet.Page.HeaderWire
