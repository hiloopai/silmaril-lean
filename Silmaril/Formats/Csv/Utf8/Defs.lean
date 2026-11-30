module

public import Silmaril.Formats.Csv.Defs
public import Init.Data.String.Basic

/-! # UTF-8 delimited rows

Records use CRLF by default, with LF as an opt-in alternative. The final
terminator is optional on input. A selected printable ASCII byte
encloses fields and is doubled to escape itself. Field bytes are
validated as UTF-8 after unescaping. Comma and double quote are the defaults.
-/

@[expose] public section

namespace Silmaril.Formats.Csv.Utf8

open Silmaril.Formats.Csv.Internal (Alphabet comma cr lf quote fieldDataFor readRecords render)

/-- A separator is tab or printable ASCII, excluding the quote and record framing bytes. -/
def Dialect.separatorOK (separator : UInt8) : Bool :=
  separator != quote && separator != cr && separator != lf &&
    (separator == 0x09 || (0x20 ≤ separator && separator ≤ 0x7E))

/-- A quote is printable ASCII and distinct from the field separator. -/
def QuotePolicy.validByte (separator quoteByte : UInt8) : Bool :=
  quoteByte != separator && (0x20 ≤ quoteByte && quoteByte ≤ 0x7E)

/-- The selected quote encloses fields and escapes itself by doubling. -/
structure QuotePolicy (separator : UInt8) where
  byte : UInt8
  valid : QuotePolicy.validByte separator byte = true

/-- The default double quote for an admitted separator. -/
def QuotePolicy.doubleQuote (separator : UInt8) (valid : Dialect.separatorOK separator = true) :
    QuotePolicy separator :=
  ⟨quote, by
    simp only [Dialect.separatorOK, Bool.and_eq_true, bne_iff_ne] at valid
    have distinct : quote ≠ separator := Ne.symm valid.1.1.1
    exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr distinct, by decide⟩⟩

/-- A single-byte separator, an exact record terminator, and doubled-quote escaping. -/
structure Dialect where
  separator : UInt8
  valid : Dialect.separatorOK separator = true
  recordEnding : RecordEnding := .crlf
  quotePolicy : QuotePolicy separator := QuotePolicy.doubleQuote separator valid

namespace Dialect

/-- Validate a separator supplied at runtime. -/
def ofSeparator (separator : UInt8) : Option Dialect :=
  if h : separatorOK separator = true then some { separator, valid := h } else none

/-- Select a quote byte while keeping the field separator and record terminator. -/
def withQuote (dialect : Dialect) (quoteByte : UInt8) : Option Dialect :=
  if h : QuotePolicy.validByte dialect.separator quoteByte = true then
    some { dialect with quotePolicy := ⟨quoteByte, h⟩ }
  else none

def csv : Dialect := { separator := comma, valid := by decide }

/-- Tab-separated records with CSV-style quoting and CRLF. -/
def tsv : Dialect := { separator := 0x09, valid := by decide }

def alphabet (dialect : Dialect) : Alphabet :=
  if dialect.separator = comma ∧ dialect.quotePolicy.byte = quote then .utf8Bytes
  else .delimited dialect.separator dialect.quotePolicy.byte

@[simp] theorem alphabet_csv : csv.alphabet = .utf8Bytes := rfl
@[simp] theorem recordEnding_csv : csv.recordEnding = .crlf := rfl

@[simp] theorem alphabet_separator (dialect : Dialect) :
    dialect.alphabet.separator = dialect.separator := by
  unfold alphabet
  split <;> simp_all

theorem alphabet_quoteByte (dialect : Dialect) :
    dialect.alphabet.quoteByte = dialect.quotePolicy.byte := by
  unfold alphabet
  split <;> simp_all [Alphabet.quoteByte]

end Dialect

/-- The unescaped field uses the extended alphabet and encodes UTF-8. -/
def fieldOK (field : Field) (dialect : Dialect := .csv) : Bool :=
  field.all (fieldDataFor dialect.alphabet) && ByteArray.validateUTF8 ⟨field.toArray⟩

/-- Every record has at least one field and each field is representable. -/
def rowsOK (rows : Rows) (dialect : Dialect := .csv) : Bool :=
  rows.all (fun row => !row.isEmpty && row.all (fieldOK · dialect))

/-- Scan with the selected separator and record terminator. -/
def Internal.scan : Bytes → (dialect : Dialect := .csv) → Option Rows
  | [], _ => some []
  | b :: bs, dialect =>
    (readRecords (b :: bs) dialect.alphabet dialect.recordEnding).map fun (row, rows) => row :: rows

/-- Decode lexical rows and reject malformed UTF-8 in any field. -/
def decode (wire : Bytes) (dialect : Dialect := .csv) : Option Rows := do
  let rows ← Internal.scan wire dialect
  if rowsOK rows dialect then some rows else none

/-- Quote every field and emit the selected terminator after every row. -/
def encode (rows : Rows) (dialect : Dialect := .csv) : Option Bytes :=
  if rowsOK rows dialect then
    some (render rows dialect.separator dialect.recordEnding dialect.alphabet.quoteByte)
  else none

end Silmaril.Formats.Csv.Utf8
