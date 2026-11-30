module

public import Silmaril.Formats.Csv.Utf8.Defs
import Silmaril.Formats.Csv.Thms
import Silmaril.Formats.Utf8.Thms
import Silmaril.Proofs.Formats.Csv.Codec

/-! Proofs for `Silmaril.Formats.Csv.Utf8.Thms`. -/

public section

namespace Silmaril.Proofs.Formats.Csv.Utf8

open Silmaril.Formats.Csv (Bytes Field Row Rows RecordEnding)
open Silmaril.Formats.Csv.Internal
open Silmaril.Formats.Csv.Utf8
open Silmaril.Formats.Csv.Utf8.Internal (scan)

private abbrev Ascii (bytes : Bytes) : Prop := ∀ b ∈ bytes, b < 0x80

private theorem ascii_tail {b : UInt8} {bs : Bytes} (h : Ascii (b :: bs)) : Ascii bs :=
  fun c mem => h c (List.mem_cons_of_mem _ mem)

private theorem bareData_eq_ascii {b : UInt8} (h : b < 0x80) :
    bareData .utf8Bytes b = textData b := by
  have low : ¬ (0x80 : UInt8) ≤ b := by
    rw [UInt8.le_iff_toNat_le]
    exact Nat.not_le_of_gt (UInt8.lt_iff_toNat_lt.mp h)
  simp [bareData, low]

private theorem quotedData_eq_ascii {b : UInt8} (h : b < 0x80) :
    quotedDataFor .utf8Bytes b = quotedData b := by
  simp [quotedDataFor, quotedData, bareData_eq_ascii h]

private theorem fieldData_eq_ascii {b : UInt8} (h : b < 0x80) :
    fieldDataFor .utf8Bytes b = fieldData b := by
  simp [fieldDataFor, fieldData, quotedData_eq_ascii h]

private theorem readQuoted_ascii (input : Bytes) (ascii : Ascii input) :
    readQuoted input .utf8Bytes = readQuoted input := by
  induction len : input.length using Nat.strongRecOn generalizing input with
  | ind n ih =>
    cases input with
    | nil => rfl
    | cons b bs =>
      rw [readQuoted.eq_def (b :: bs) .utf8Bytes, readQuoted.eq_def (b :: bs) .ascii]
      by_cases start : b = quote
      · cases bs with
        | nil => simp [start]
        | cons c cs =>
          have smaller : cs.length < n := by simp at len; omega
          have tail := ih cs.length smaller cs (ascii_tail (ascii_tail ascii)) rfl
          simp [start, tail]
          rfl
      · have smaller : bs.length < n := by simp at len; omega
        have tail := ih bs.length smaller bs (ascii_tail ascii) rfl
        simp [start, quotedData_eq_ascii (ascii b List.mem_cons_self), tail]
        rfl

private theorem takeDrop_ascii (input : Bytes) (ascii : Ascii input) :
    input.takeWhile (bareData .utf8Bytes) = input.takeWhile textData ∧
      input.dropWhile (bareData .utf8Bytes) = input.dropWhile textData := by
  induction input with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    obtain ⟨take, drop⟩ := ih (ascii_tail ascii)
    simp [List.takeWhile_cons, List.dropWhile_cons, bareData_eq_ascii (ascii b List.mem_cons_self),
      take, drop]

private theorem readField_ascii (input : Bytes) (ascii : Ascii input) :
    readField input .utf8Bytes = readField input := by
  cases input with
  | nil => rfl
  | cons b bs =>
    rw [readField.eq_def (b :: bs) .utf8Bytes, readField.eq_def (b :: bs) .ascii]
    by_cases start : b = quote
    · simp [start, readQuoted_ascii bs (ascii_tail ascii)]
    · obtain ⟨take, drop⟩ := takeDrop_ascii (b :: bs) ascii
      have asciiQuote : b ≠ Alphabet.ascii.quoteByte := start
      have utf8Quote : b ≠ Alphabet.utf8Bytes.quoteByte := start
      simp only [ite_eq_right asciiQuote, ite_eq_right utf8Quote, bareData_ascii]
      congr

private theorem cr_ne_comma : cr ≠ comma := by decide

private theorem readRecords_ascii (input : Bytes) (ascii : Ascii input) :
    readRecords input .utf8Bytes = readRecords input := by
  induction len : input.length using Nat.strongRecOn generalizing input with
  | ind n ih =>
    rw [readRecords.eq_def input .utf8Bytes, readRecords.eq_def input .ascii, readField_ascii input ascii]
    cases hf : readField input with
    | none => rfl
    | some p =>
      obtain ⟨wire, _, shaped⟩ := Silmaril.Proofs.Formats.Csv.readField_sound hf
      have suffix : Ascii p.rest := fun b mem => ascii b (by rw [shaped]; exact List.mem_append_right _ mem)
      rcases p with ⟨field, rest, bound⟩
      cases rest with
      | nil => rfl
      | cons b bs =>
        change (b :: bs).length ≤ input.length at bound
        by_cases separator : b = comma
        · have smaller : bs.length < n := by simp at bound; omega
          have tail := ih bs.length smaller bs (ascii_tail suffix) rfl
          simp [separator, tail]
        · by_cases line : b = cr
          · cases bs with
            | nil => simp [line, cr_ne_comma, readRecordEnd]
            | cons c rest =>
              cases rest with
              | nil =>
                by_cases hlf : c = lf <;> simp [line, cr_ne_comma, readRecordEnd, hlf]
              | cons d ds =>
                have smaller : (d :: ds).length < n := by simp at bound ⊢; omega
                have tail := ih _ smaller (d :: ds) (ascii_tail (ascii_tail suffix)) rfl
                by_cases hlf : c = lf
                · simp [line, cr_ne_comma, readRecordEnd, hlf, tail]
                · simp [line, cr_ne_comma, readRecordEnd, hlf]
          · simp [separator, readRecordEnd, line]

private theorem scan_ascii (wire : Bytes) (ascii : Ascii wire) :
    scan wire = Silmaril.Formats.Csv.decode wire := by
  cases wire with
  | nil => rfl
  | cons b bs => simp [scan, Silmaril.Formats.Csv.decode, readRecords_ascii (b :: bs) ascii]

private theorem rowsOK_iff (rows : Rows) (dialect : Dialect := .csv) : rowsOK rows dialect = true ↔
    ∀ row ∈ rows, row ≠ [] ∧ ∀ field ∈ row, fieldOK field dialect = true := by
  simp [rowsOK, Bool.and_eq_true]

private theorem fieldOK_ascii {field : Field} (ascii : Ascii field) :
    fieldOK field = true ↔ field.all fieldData = true := by
  have valid : ByteArray.validateUTF8 ⟨field.toArray⟩ = true :=
    Silmaril.Formats.Utf8.validateUTF8_iff.mpr (by simpa using Silmaril.Formats.Utf8.isWellFormed_of_ascii ascii)
  simp only [fieldOK, valid, Bool.and_true, List.all_eq_true]
  change (∀ b ∈ field, fieldDataFor .utf8Bytes b = true) ↔ _
  constructor <;> intro ok b mem
  · simpa only [fieldData_eq_ascii (ascii b mem)] using ok b mem
  · simpa only [fieldData_eq_ascii (ascii b mem)] using ok b mem

private theorem strictField_ascii {field : Field} (ok : field.all fieldData = true) : Ascii field := by
  intro b mem
  have byte := List.all_eq_true.mp ok b mem
  simp [fieldData, quotedData, textData, quote, comma, cr, lf, UInt8.le_iff_toNat_le, or_assoc] at byte
  rw [UInt8.lt_iff_toNat_lt]
  change b.toNat < 128
  rcases byte with h | h | h | h | h | h | h <;> first | (subst b; decide) | omega

private theorem rowsOK_of_strict {rows : Rows} (h : Silmaril.Formats.Csv.WellFormed rows) :
    rowsOK rows = true := by
  apply (rowsOK_iff rows).mpr
  intro row mem
  refine ⟨(h row mem).1, ?_⟩
  intro field inRow
  have valid := (h row mem).2 field inRow
  exact (fieldOK_ascii (strictField_ascii valid)).mpr valid

theorem decode_eq_ascii (wire : Bytes) (ascii : ∀ b ∈ wire, b < 0x80) :
    decode wire = Silmaril.Formats.Csv.decode wire := by
  unfold decode
  rw [scan_ascii wire ascii]
  cases result : Silmaril.Formats.Csv.decode wire with
  | none => rfl
  | some rows =>
    have source := (Silmaril.Formats.Csv.decode_eq_some_iff _ _).mp result
    have ok := rowsOK_of_strict (Silmaril.Formats.Csv.parses_wellFormed source)
    simp [ok]

theorem encode_eq_ascii (rows : Rows)
    (ascii : ∀ row ∈ rows, ∀ field ∈ row, ∀ b ∈ field, b < 0x80) :
    encode rows = Silmaril.Formats.Csv.encode rows := by
  unfold encode Silmaril.Formats.Csv.encode
  have same : rowsOK rows = rows.all (fun row => !row.isEmpty && row.all (·.all fieldData)) := by
    apply Bool.eq_iff_iff.mpr
    rw [rowsOK_iff]
    simp only [List.all_eq_true, Bool.and_eq_true]
    constructor
    · intro ok row mem
      exact ⟨by simpa using (ok row mem).1, fun field inRow =>
        List.all_eq_true.mp ((fieldOK_ascii (ascii row mem field inRow)).mp ((ok row mem).2 field inRow))⟩
    · intro ok row mem
      exact ⟨by simpa using (ok row mem).1, fun field inRow =>
        (fieldOK_ascii (ascii row mem field inRow)).mpr (List.all_eq_true.mpr ((ok row mem).2 field inRow))⟩
  rw [same]
  rfl

private theorem separator_ne_quote (dialect : Dialect) :
    dialect.separator ≠ dialect.alphabet.quoteByte := by
  rw [Dialect.alphabet_quoteByte]
  have h := dialect.quotePolicy.valid
  simp only [QuotePolicy.validByte, Bool.and_eq_true, bne_iff_ne] at h
  exact Ne.symm h.1

private theorem control_ne_quote (dialect : Dialect) {byte : UInt8} (low : byte < 0x20) :
    byte ≠ dialect.alphabet.quoteByte := by
  rw [Dialect.alphabet_quoteByte]
  have h := dialect.quotePolicy.valid
  simp only [QuotePolicy.validByte, Bool.and_eq_true] at h
  intro same
  rw [← same] at h
  exact Nat.not_le_of_gt (UInt8.lt_iff_toNat_lt.mp low)
    (UInt8.le_iff_toNat_le.mp (of_decide_eq_true h.2.1))

private theorem cr_ne_separator (dialect : Dialect) : cr ≠ dialect.separator := by
  have h := dialect.valid
  simp only [Dialect.separatorOK, Bool.and_eq_true, bne_iff_ne] at h
  exact Ne.symm h.1.1.2

private theorem lf_ne_separator (dialect : Dialect) : lf ≠ dialect.separator := by
  have h := dialect.valid
  simp only [Dialect.separatorOK, Bool.and_eq_true, bne_iff_ne] at h
  exact Ne.symm h.1.2

private theorem readPrintedField (dialect : Dialect) (field tail : Bytes)
    (ok : fieldOK field dialect = true)
    (boundary : tail.head? ≠ some dialect.alphabet.quoteByte) :
    ∃ p, readField (quoteField field dialect.alphabet.quoteByte ++ tail) dialect.alphabet = some p ∧
      p.field = field ∧ p.rest = tail := by
  have alphabet : field.all (fieldDataFor dialect.alphabet) = true := by
    simp only [fieldOK, Bool.and_eq_true] at ok
    exact ok.1
  obtain ⟨p, hp, hf, ht⟩ := Silmaril.Proofs.Formats.Csv.readQuoted_complete dialect.alphabet field tail
    alphabet boundary
  have shaped : quoteField field dialect.alphabet.quoteByte ++ tail = dialect.alphabet.quoteByte ::
      (escape field dialect.alphabet.quoteByte ++ dialect.alphabet.quoteByte :: tail) := by
    simp [quoteField, List.append_assoc]
  rw [shaped]
  refine ⟨⟨p.field, p.rest, by have := p.rest_le; simp at *; omega⟩, ?_, hf, ht⟩
  simp [readField, hp]

private theorem readRecords_renderRow (dialect : Dialect) {row : Row} {tail : Bytes} {later : Rows}
    (ok : row ≠ [] ∧ ∀ field ∈ row, fieldOK field dialect = true)
    (next : scan tail dialect = some later) :
    readRecords (renderRow row dialect.separator dialect.recordEnding dialect.alphabet.quoteByte ++ tail)
      dialect.alphabet dialect.recordEnding = some (row, later) := by
  induction row with
  | nil => exact (ok.1 rfl).elim
  | cons field fields ih =>
    have good : fieldOK field dialect = true := ok.2 field List.mem_cons_self
    cases fields with
    | nil =>
      generalize mode : dialect.recordEnding = ending
      have boundary : (ending.bytes ++ tail).head? ≠ some dialect.alphabet.quoteByte := by
        cases ending with
        | crlf => simpa [RecordEnding.bytes] using control_ne_quote dialect (by decide : cr < 0x20)
        | lf => simpa [RecordEnding.bytes] using control_ne_quote dialect (by decide : lf < 0x20)
      obtain ⟨⟨value, rest, _⟩, hp, hf, hr⟩ :=
        readPrintedField dialect field (ending.bytes ++ tail) good boundary
      change value = field at hf
      change rest = ending.bytes ++ tail at hr
      subst value rest
      have shaped : renderRow [field] dialect.separator ending dialect.alphabet.quoteByte ++ tail =
          quoteField field dialect.alphabet.quoteByte ++ (ending.bytes ++ tail) := by
        simp [renderRow, List.append_assoc]
      rw [shaped, readRecords.eq_def, hp, Dialect.alphabet_separator]
      cases tail with
      | nil =>
        have eq : later = [] := (Option.some.inj next).symm
        subst later
        cases ending with
        | crlf => simp [RecordEnding.bytes, readRecordEnd, cr_ne_separator]
        | lf => simp [RecordEnding.bytes, readRecordEnd, lf_ne_separator]
      | cons b bs =>
        cases readTail : readRecords (b :: bs) dialect.alphabet ending with
        | none => simp [scan, mode, readTail] at next
        | some pair =>
          obtain ⟨row, rest⟩ := pair
          have eq : row :: rest = later := by simpa [scan, mode, readTail] using next
          subst later
          cases ending with
          | crlf => simp [RecordEnding.bytes, readRecordEnd, cr_ne_separator, readTail]
          | lf => simp [RecordEnding.bytes, readRecordEnd, lf_ne_separator, readTail]
    | cons f fs =>
      have all : f :: fs ≠ [] ∧ ∀ cell ∈ f :: fs, fieldOK cell dialect = true :=
        ⟨by simp, fun cell mem => ok.2 cell (List.mem_cons_of_mem _ mem)⟩
      let suffix := renderRow (f :: fs) dialect.separator dialect.recordEnding dialect.alphabet.quoteByte ++ tail
      have boundary : (dialect.separator :: suffix).head? ≠ some dialect.alphabet.quoteByte := by
        simpa using separator_ne_quote dialect
      obtain ⟨⟨value, rest, _⟩, hp, hf, hr⟩ :=
        readPrintedField dialect field (dialect.separator :: suffix) good boundary
      change value = field at hf
      change rest = dialect.separator :: suffix at hr
      subst value rest
      have shaped :
          renderRow (field :: f :: fs) dialect.separator dialect.recordEnding dialect.alphabet.quoteByte ++ tail =
          quoteField field dialect.alphabet.quoteByte ++ dialect.separator :: suffix := by
        simp [suffix, renderRow, List.append_assoc]
      rw [shaped, readRecords.eq_def, hp, Dialect.alphabet_separator]
      simp [suffix, ih all]

private theorem scan_render (dialect : Dialect) (rows : Rows) (ok : rowsOK rows dialect = true) :
    scan (render rows dialect.separator dialect.recordEnding dialect.alphabet.quoteByte) dialect = some rows := by
  induction rows with
  | nil => simp only [render, List.flatMap_nil, scan]
  | cons row rows ih =>
    have all := (rowsOK_iff _ dialect).mp ok
    have hrow := all row List.mem_cons_self
    have hrows := (rowsOK_iff _ dialect).mpr fun item mem => all item (List.mem_cons_of_mem _ mem)
    have scanned := readRecords_renderRow dialect hrow (ih hrows)
    have nonempty : renderRow row dialect.separator dialect.recordEnding dialect.alphabet.quoteByte ++
        render rows dialect.separator dialect.recordEnding dialect.alphabet.quoteByte ≠ [] := by
      simp [Silmaril.Proofs.Formats.Csv.renderRow_ne_nil hrow.1 dialect.separator dialect.recordEnding
        dialect.alphabet.quoteByte]
    rw [render, List.flatMap_cons]
    change scan (renderRow row dialect.separator dialect.recordEnding dialect.alphabet.quoteByte ++
      render rows dialect.separator dialect.recordEnding dialect.alphabet.quoteByte) dialect = _
    cases form : renderRow row dialect.separator dialect.recordEnding dialect.alphabet.quoteByte ++
        render rows dialect.separator dialect.recordEnding dialect.alphabet.quoteByte with
    | nil => exact (nonempty form).elim
    | cons b bs => simp [scan, form ▸ scanned]

theorem decode_encode {dialect : Dialect} {rows : Rows} {wire : Bytes}
    (h : encode rows dialect = some wire) : decode wire dialect = some rows := by
  unfold encode at h
  split at h
  next ok =>
    have eq : render rows dialect.separator dialect.recordEnding dialect.alphabet.quoteByte = wire :=
      Option.some.inj h
    subst wire
    simp [decode, scan_render dialect rows ok, ok]
  next => cases h

theorem decode_rowsOK {dialect : Dialect} {wire : Bytes} {rows : Rows}
    (h : decode wire dialect = some rows) : rowsOK rows dialect = true := by
  unfold decode at h
  cases scanned : scan wire dialect with
  | none => simp [scanned] at h
  | some result =>
    rw [scanned] at h
    change (if rowsOK result dialect then some result else none) = some rows at h
    split at h
    next ok => cases h; exact ok
    next => cases h

theorem decode_fields_utf8 {dialect : Dialect} {wire : Bytes} {rows : Rows}
    (h : decode wire dialect = some rows) :
    ∀ row ∈ rows, ∀ field ∈ row, (⟨field.toArray⟩ : ByteArray).IsValidUTF8 := by
  intro row mem field inRow
  have fieldGood := ((rowsOK_iff _ dialect).mp (decode_rowsOK h) row mem).2 field inRow
  simp only [fieldOK, Bool.and_eq_true] at fieldGood
  exact ByteArray.validateUTF8_eq_true_iff.mp fieldGood.2

end Silmaril.Proofs.Formats.Csv.Utf8
