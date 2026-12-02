module

public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.Defs
import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection.Thms
import Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.Agreement
import Silmaril.Formats.Spki.Thms
import Silmaril.Formats.Utf8.Thms

public section

namespace Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection

open Silmaril.SQLite.Relational
open Silmaril.Formats.Sqlite.ResultInterop.Utf8
open Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection
open Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.Internal
open Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection (Selection observe)
open Silmaril.Formats.Csv hiding decode encode
open Silmaril.Formats.Csv.Internal (escape fieldDataFor quote quoteField render renderRow)
open Silmaril.Formats.Csv.Utf8 (Dialect fieldOK rowsOK)
open Silmaril.Formats.Spki (decimal isDecimal_iff isDigit)

private theorem measureTextFrom_eq (text : String) (offset total : Nat) :
    let suffix := text.toByteArray.data.toList.drop offset
    measureTextFrom text offset total =
      if suffix.all (fieldDataFor Dialect.tsv.alphabet) then
        some (total + (escape suffix quote).length)
      else none := by
  dsimp only
  rw [measureTextFrom]
  split
  next bound =>
    have inBounds : offset < text.toByteArray.data.toList.length := by simpa using bound
    have byte : text.getUTF8Byte ⟨offset⟩ bound = text.toByteArray.data.toList[offset] := by
      simp [String.getUTF8Byte, ByteArray.getElem_eq_getElem_data]
    rw [byte, List.drop_eq_getElem_cons inBounds]
    by_cases valid : fieldDataFor Dialect.tsv.alphabet text.toByteArray.data.toList[offset] = true
    · simp only [valid, ite_true, List.all_cons, Bool.true_and]
      rw [measureTextFrom_eq]
      split
      · rw [escape]
        split <;> simp only [List.length_cons, Option.some.injEq] <;> omega
      · rfl
    · simp only [List.all_cons, Bool.and_eq_true, valid, Bool.false_eq_true, false_and, ite_false]
  next bound =>
    rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt bound)]
    simp [escape]
termination_by text.utf8ByteSize - offset

private def fieldSize (field : Field) : Option Nat :=
  if fieldOK field .tsv then some (quoteField field quote).length else none

private theorem validateString (s : String) :
    (⟨s.toByteArray.data.toList.toArray⟩ : ByteArray).validateUTF8 = true := by
  have same : (⟨s.toByteArray.data.toList.toArray⟩ : ByteArray) = s.toByteArray := by
    apply ByteArray.ext
    simp
  rw [same, ByteArray.validateUTF8_eq_true_iff]
  exact s.isValidUTF8

private theorem measureText_eq (s : String) :
    measureTextFrom s 0 2 = fieldSize s.toByteArray.data.toList := by
  rw [measureTextFrom_eq]
  simp only [List.drop_zero, fieldSize, fieldOK, validateString, Bool.and_true, quoteField,
    List.length_cons, List.length_append]
  split
  · simp; omega
  · rfl

private theorem measureTaggedText_eq (s : String) :
    measureTextFrom s 0 3 = fieldSize (Typed.Internal.textTag :: s.toByteArray.data.toList) := by
  have tag : Typed.Internal.textTag :: s.toByteArray.data.toList =
      ("T" ++ s).toByteArray.data.toList := by
    rw [String.toByteArray_append, ByteArray.toList_data_append]
    rfl
  rw [fieldSize, fieldOK, show
    (⟨(Typed.Internal.textTag :: s.toByteArray.data.toList).toArray⟩ : ByteArray).validateUTF8 = true by
      rw [tag]; exact validateString _]
  rw [measureTextFrom_eq]
  have admitted : fieldDataFor Dialect.tsv.alphabet Typed.Internal.textTag = true := by decide
  have distinct : Typed.Internal.textTag ≠ quote := by decide
  simp only [List.drop_zero, admitted, distinct, List.all_cons, Bool.true_and, Bool.and_true,
    quoteField, escape, ite_false, List.length_cons, List.length_append]
  split
  · simp; omega
  · rfl

private theorem decimalWidth_eq (n : Nat) : decimalWidth n = (decimal n).length := by
  rw [decimalWidth, decimal]
  split
  · rfl
  · simp [decimalWidth_eq (n / 10)]
termination_by n
decreasing_by omega

private theorem digit_range {n : Nat} {b : UInt8} (mem : b ∈ decimal n) :
    0x30 ≤ b ∧ b ≤ 0x39 := by
  have dec := isDecimal_iff.mpr ⟨n, rfl⟩
  rcases dec with zero | ⟨d, ds, positive, low, high, tail⟩
  · simp [zero] at mem
    subst b
    decide
  · rw [positive, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact ⟨UInt8.le_trans (by decide : (0x30 : UInt8) ≤ 0x31) low, high⟩
    · simpa [isDigit] using tail b mem

private theorem escape_eq (field : Field) (h : ∀ b ∈ field, b ≠ quote) :
    escape field quote = field := by
  induction field with
  | nil => rfl
  | cons b tail ih =>
    rw [escape, ite_eq_right (h b List.mem_cons_self), ih (fun c mem => h c (List.mem_cons_of_mem _ mem))]

private theorem measureInteger_eq (value : Int32) :
    some (3 + decimalWidth value.toInt.natAbs + if value.toInt < 0 then 1 else 0) =
      fieldSize (Typed.Internal.textTag :: Typed.Codecs.int32Text value) := by
  let field := Typed.Internal.textTag :: Typed.Codecs.int32Text value
  change some _ = fieldSize field
  have byteKind : ∀ b ∈ field, b = 0x54 ∨ b = 0x2D ∨ (0x30 ≤ b ∧ b ≤ 0x39) := by
    intro b mem
    simp only [field, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact Or.inl rfl
    right
    unfold Typed.Codecs.int32Text Typed.Codecs.Internal.signedText at mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact Or.inl rfl
      · exact Or.inr (digit_range mem)
    · exact Or.inr (digit_range mem)
  have okByte : ∀ (b : UInt8), b = 0x54 ∨ b = 0x2D ∨ (0x30 ≤ b ∧ b ≤ 0x39) →
      fieldDataFor Dialect.tsv.alphabet b = true ∧ b < 0x80 ∧ b ≠ quote := by
    intro b h
    rcases h with rfl | rfl | ⟨lo, hi⟩
    · decide
    · decide
    have space := UInt8.le_trans (by decide : (0x20 : UInt8) ≤ 0x30) lo
    have tilde := UInt8.le_trans hi (by decide : (0x39 : UInt8) ≤ 0x7E)
    have ascii := UInt8.lt_of_le_of_lt hi (by decide : (0x39 : UInt8) < 0x80)
    have ne (c : UInt8) (h : c < 0x30) : b ≠ c := by
      intro eq
      rw [eq, UInt8.le_iff_toNat_le] at lo
      rw [UInt8.lt_iff_toNat_lt] at h
      omega
    have bare : Silmaril.Formats.Csv.Internal.bareData (.delimited 0x09 quote) b = true := by
      simp only [Silmaril.Formats.Csv.Internal.bareData, bne, beq_eq_false_iff_ne.mpr (ne 0x09 (by decide)),
        beq_eq_false_iff_ne.mpr (ne quote (by decide)), Bool.not_false, space, tilde, decide_true, Bool.true_and, Bool.true_or]
    exact ⟨by simp [fieldDataFor, Silmaril.Formats.Csv.Internal.quotedDataFor, show
      Dialect.tsv.alphabet = .delimited 0x09 quote from rfl, bare], ascii, ne quote (by decide)⟩
  have valid := Silmaril.Formats.Utf8.isWellFormed_of_ascii
    (w := field) (fun b mem => (okByte b (byteKind b mem)).2.1)
  have utf8 : (⟨field.toArray⟩ : ByteArray).validateUTF8 = true :=
    Silmaril.Formats.Utf8.validateUTF8_iff.mpr (by simpa using valid)
  have ok := List.all_eq_true.mpr (fun b mem => (okByte b (byteKind b mem)).1)
  simp only [fieldSize, fieldOK, ok, utf8, Bool.and_self, ite_true, quoteField, List.length_cons,
    List.length_append,
    escape_eq field (fun b mem => (okByte b (byteKind b mem)).2.2), field]
  rw [decimalWidth_eq]
  unfold Typed.Codecs.int32Text Typed.Codecs.Internal.signedText
  split <;> simp <;> omega

private theorem measureCell_eq (column : Column) (index : Nat)
    (value : Option Silmaril.Formats.Arrow.MixedFlat.Events.Cell) :
    measureCell column index value =
      (Typed.Internal.exportCell (Csv.codecs column) index value).map fieldSize := by
  cases value with
  | none =>
    change (Except.ok (ε := Typed.Error) (some 3)) = .ok (fieldSize [Typed.Internal.nullTag])
    rfl
  | some value =>
    rcases value with (v | _ | _)
    · cases column <;> cases v <;>
        simp [measureCell, Typed.Internal.exportCell, Csv.codecs, Typed.Codecs.int32,
          Typed.Utf8.string, Except.map, measureInteger_eq, measureTaggedText_eq]
    · cases column <;> rfl
    · cases column <;> rfl

private def renderTsvRow (row : Formats.Csv.Row) : Bytes := renderRow row 0x09 .crlf quote

private def rowSize (row : Formats.Csv.Row) : Option Nat :=
  if rowsOK [row] .tsv then some (renderTsvRow row).length else none

private theorem measureRecord_eq (first second : Field) :
    measureRecord (fieldSize first) (fieldSize second) = rowSize [first, second] := by
  unfold measureRecord fieldSize rowSize
  simp only [rowsOK, List.all_cons, List.all_nil, List.isEmpty_cons, Bool.not_false,
    Bool.and_true, Bool.true_and, Bool.and_eq_true]
  split <;> split <;>
    simp_all [Bind.bind, Option.bind, renderTsvRow, renderRow, RecordEnding.bytes]; omega

private theorem measureHeader_eq (descriptor : Descriptor) :
    measureHeader descriptor = rowSize (Typed.header (Csv.csvSchema descriptor)) := by
  rcases descriptor with ⟨order, integer, text⟩
  cases order <;>
    simp [measureHeader, Descriptor.arrange, Typed.header, Csv.csvSchema, Descriptor.schema,
      Descriptor.fields, Silmaril.Formats.Arrow.MixedFlat.Events.schema, List.ofFn_succ,
      measureText_eq, measureRecord_eq]
  all_goals rfl

private theorem exportRow_two (descriptor : Descriptor) (row : Silmaril.Formats.Sqlite.ResultInterop.Utf8.Row descriptor) :
    let columns := descriptor.arrange Column.integer Column.text
    Typed.Internal.exportRow (Csv.csvSchema descriptor) Csv.codecs row = (do
      let first ← Typed.Internal.exportCell (Csv.codecs columns.1) 0 (row (0 : Fin 2))
      let second ← Typed.Internal.exportCell (Csv.codecs columns.2) 1 (row (1 : Fin 2))
      return [first, second]) := by
  rcases descriptor with ⟨order, integer, text⟩
  cases order <;>
    simp [Typed.Internal.exportRow, Typed.Internal.collect, Csv.csvSchema, Descriptor.arrange,
      Descriptor.schema, Descriptor.fields, Silmaril.Formats.Arrow.MixedFlat.Events.schema,
      List.ofFn_succ, Bind.bind, Except.bind, Pure.pure, Except.pure]
  all_goals
    simp only [← Fin.succ_zero_eq_one, Fin.cases_succ]
    generalize Typed.Internal.exportCell (Csv.codecs _) 0 (row (0 : Fin 2)) = first
    generalize Typed.Internal.exportCell (Csv.codecs _) 1 (row (Fin.succ 0)) = second
    cases first <;> cases second <;> rfl

private theorem measureRow_eq (descriptor : Descriptor) (row : Silmaril.Formats.Sqlite.ResultInterop.Utf8.Row descriptor) :
    measureRow descriptor row =
      (Typed.Internal.exportRow (Csv.csvSchema descriptor) Csv.codecs row).map rowSize := by
  rw [exportRow_two]
  simp only [measureRow, measureCell_eq]
  cases Typed.Internal.exportCell (Csv.codecs (descriptor.arrange Column.integer Column.text).1)
    0 (row (0 : Fin 2)) <;>
    cases Typed.Internal.exportCell (Csv.codecs (descriptor.arrange Column.integer Column.text).2)
      1 (row (1 : Fin 2)) <;>
    simp [Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure, measureRecord_eq]

private def renderTsv (rows : Rows) : Bytes := render rows 0x09 .crlf quote

private theorem measuredRows (rows : Rows) (total : Option Nat) :
    rows.foldl (fun total row => addSize total (rowSize row)) total =
      if rowsOK rows .tsv then total.map (· + (renderTsv rows).length) else none := by
  induction rows generalizing total with
  | nil => cases total <;> rfl
  | cons row rows ih =>
    rw [List.foldl_cons, ih]
    have valid : rowsOK (row :: rows) .tsv = (rowsOK [row] .tsv && rowsOK rows .tsv) := by
      simp [rowsOK]
    rw [valid]
    have size : (renderTsv (row :: rows)).length =
        (renderTsvRow row).length + (renderTsv rows).length := by
      simp [renderTsv, renderTsvRow, render]
    rw [size]
    cases total <;> cases head : rowsOK [row] .tsv <;> cases tail : rowsOK rows .tsv <;>
      simp [rowSize, head, addSize, Bind.bind, Option.bind, Nat.add_assoc]

private theorem measuredBody (descriptor : Descriptor) (table : Table descriptor)
    (total : Option Nat) :
    table.foldlM (fun total row => (measureRow descriptor row).map (addSize total)) total =
      (table.mapM (Typed.Internal.exportRow (Csv.csvSchema descriptor) Csv.codecs)).map
        (fun rows => rows.foldl (fun total row => addSize total (rowSize row)) total) := by
  induction table generalizing total with
  | nil => rfl
  | cons row table ih =>
    let emitRow : Silmaril.Formats.Sqlite.ResultInterop.Utf8.Row descriptor → Except Typed.Error Formats.Csv.Row :=
      Typed.Internal.exportRow (Csv.csvSchema descriptor) Csv.codecs
    change (row :: table).foldlM _ total = ((row :: table).mapM emitRow).map _
    rw [List.foldlM_cons, List.mapM_cons, measureRow_eq]
    change ((emitRow row).map rowSize).map (addSize total) >>= _ = _
    cases h : emitRow row with
    | error e => rfl
    | ok emitted =>
      change table.foldlM _ (addSize total (rowSize emitted)) = _
      rw [ih]
      change ((table.mapM emitRow).map _) = _
      cases table.mapM emitRow <;> rfl

private theorem measureTable_eq (descriptor : Descriptor) (table : Table descriptor) :
    measureTable descriptor table =
      (Typed.Utf8.encode (Csv.csvSchema descriptor) Csv.codecs table .tsv).map List.length := by
  simp only [measureTable, measureHeader_eq, measuredBody, Typed.Utf8.encode, Typed.exportRows]
  cases table.mapM (Typed.Internal.exportRow (Csv.csvSchema descriptor) Csv.codecs) with
  | error e => rfl
  | ok rows =>
    simp only [Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure]
    let header := Typed.header (Csv.csvSchema descriptor)
    have init : addSize (some 0) (rowSize header) = rowSize header := by
      cases rowSize header <;> simp [addSize, Bind.bind, Option.bind]
    have allRows : (header :: rows).foldl (fun total row => addSize total (rowSize row)) (some 0) =
        rows.foldl (fun total row => addSize total (rowSize row)) (rowSize header) := by
      rw [List.foldl_cons, init]
    rw [← allRows]
    rw [measuredRows]
    change _ = (Except.map List.length
      (match Silmaril.Formats.Csv.Utf8.encode (header :: rows) .tsv with
      | some wire => Except.ok (ε := Typed.Error) wire
      | none => Except.error .unrepresentableWire))
    cases good : rowsOK (header :: rows) .tsv with
    | false => simp [Silmaril.Formats.Csv.Utf8.encode, good, Except.map]
    | true =>
      simp only [good, ite_true, Option.map_some, Nat.zero_add, Silmaril.Formats.Csv.Utf8.encode, Except.map]
      rfl

variable {Expr : Type} {schema : TableSchema Affinity Expr}
variable {sem : TableSemantics SqlValue Affinity Expr}

theorem measure_of_encode {limits : Csv.Limits} {selection : Selection schema}
    {source : CheckedTable ValueModel.sqlValue sem schema} {wire : Bytes}
    (written : encode limits selection source = .ok wire) :
    Csv.Projection.measure limits.maxRows selection source = .ok wire.length := by
  unfold encode at written
  unfold Csv.Projection.measure prepare
  split at written <;> rename_i cap
  · cases written
  rw [ite_eq_right cap]
  unfold Csv.encode at written
  split at written
  · cases written
  cases converted : toTable selection.descriptor (observe selection source) with
  | error cause => simp [converted, Except.mapError, Bind.bind, Except.bind] at written
  | ok table =>
    simp only [Except.mapError, Bind.bind, Except.bind, measureTable_eq]
    cases emitted : Typed.Utf8.encode (Csv.csvSchema selection.descriptor) Csv.codecs table .tsv with
    | error cause => simp [converted, emitted, Except.mapError, Bind.bind, Except.bind] at written
    | ok bytes =>
      simp only [converted, emitted, Except.mapError, Bind.bind, Except.bind] at written
      split at written
      · cases written
      · cases written
        rfl

theorem encodePreflight_eq_encode (limits : Csv.Limits) (selection : Selection schema)
    (source : CheckedTable ValueModel.sqlValue sem schema) :
    encodePreflight limits selection source = encode limits selection source := by
  unfold encodePreflight prepare encode
  split <;> rename_i cap
  · rfl
  have rows := (Parquet.Projection.observe_eq selection source)
  have within : ¬ (observe selection source).length > limits.maxRows := by simpa [rows] using cap
  unfold Csv.encode
  rw [ite_eq_right within]
  cases toTable selection.descriptor (observe selection source) with
  | error cause => rfl
  | ok table =>
    simp only [Except.mapError, Bind.bind, Except.bind, measureTable_eq]
    cases emitted : Typed.Utf8.encode (Csv.csvSchema selection.descriptor) Csv.codecs table .tsv with
    | error cause => rfl
    | ok bytes => simp [emitted, Except.map, Pure.pure, Except.pure]

theorem encodePreflight_byteLimit {limits : Csv.Limits} {selection : Selection schema}
    {source : CheckedTable ValueModel.sqlValue sem schema} {size : Nat}
    (measured : measure limits.maxRows selection source = .ok size) (over : size > limits.maxBytes) :
    encodePreflight limits selection source = .error (.byteLimit limits.maxBytes size) := by
  unfold Csv.Projection.measure at measured
  unfold encodePreflight
  cases prepared : prepare limits.maxRows selection source with
  | error cause => simp [prepared, Except.map] at measured
  | ok values =>
    rcases values with ⟨count, table⟩
    simp only [prepared, Except.map, Except.ok.injEq] at measured
    subst size
    simp [over, Bind.bind, Except.bind]

theorem encodePreflight_readback {limits : Csv.Limits} {selection : Selection schema}
    {source : CheckedTable ValueModel.sqlValue sem schema} {wire : Bytes}
    (written : encodePreflight limits selection source = .ok wire) :
    ∃ table : Table selection.descriptor,
      toTable selection.descriptor (observe selection source) = .ok table ∧
      Csv.decode limits selection.descriptor wire .tsv = .ok ⟨table, observe selection source⟩ := by
  rw [encodePreflight_eq_encode] at written
  exact encode_readback written

end Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection
