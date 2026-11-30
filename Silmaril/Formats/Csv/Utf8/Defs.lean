module

public import Silmaril.Formats.Csv.Defs
public import Init.Data.String.Basic

/-! # UTF-8 delimited rows

Records use CRLF with an optional final terminator. Double quotes enclose
fields, and a doubled double quote is the only escape. Field bytes are
validated as UTF-8 after unescaping. The separator defaults to comma.
-/

@[expose] public section

namespace Silmaril.Formats.Csv.Utf8

open Silmaril.Formats.Csv.Internal (Alphabet comma cr lf quote fieldDataFor readRecords render)

/-- A separator is tab or printable ASCII, excluding the quote and record framing bytes. -/
def Dialect.separatorOK (separator : UInt8) : Bool :=
  separator != quote && separator != cr && separator != lf &&
    (separator == 0x09 || (0x20 ≤ separator && separator ≤ 0x7E))

/-- A single-byte separator with double-quote escaping and CRLF record framing. -/
structure Dialect where
  separator : UInt8
  valid : Dialect.separatorOK separator = true

namespace Dialect

/-- Validate a separator supplied at runtime. -/
def ofSeparator (separator : UInt8) : Option Dialect :=
  if h : separatorOK separator = true then some ⟨separator, h⟩ else none

def csv : Dialect := ⟨comma, by decide⟩

/-- Tab-separated records with CSV-style quoting and CRLF. -/
def tsv : Dialect := ⟨0x09, by decide⟩

def alphabet (dialect : Dialect) : Alphabet :=
  if dialect.separator = comma then .utf8Bytes else .delimited dialect.separator

@[simp] theorem alphabet_csv : csv.alphabet = .utf8Bytes := rfl

@[simp] theorem alphabet_separator (dialect : Dialect) :
    dialect.alphabet.separator = dialect.separator := by
  by_cases h : dialect.separator = comma <;> simp [alphabet, h]

end Dialect

/-- The unescaped field uses the extended alphabet and encodes UTF-8. -/
def fieldOK (field : Field) (dialect : Dialect := .csv) : Bool :=
  field.all (fieldDataFor dialect.alphabet) && ByteArray.validateUTF8 ⟨field.toArray⟩

/-- Every record has at least one field and each field is representable. -/
def rowsOK (rows : Rows) (dialect : Dialect := .csv) : Bool :=
  rows.all (fun row => !row.isEmpty && row.all (fieldOK · dialect))

/-- Scan the shared quote and CRLF grammar with the selected separator. -/
def Internal.scan : Bytes → (dialect : Dialect := .csv) → Option Rows
  | [], _ => some []
  | b :: bs, dialect => (readRecords (b :: bs) dialect.alphabet).map fun (row, rows) => row :: rows

/-- Decode lexical rows and reject malformed UTF-8 in any field. -/
def decode (wire : Bytes) (dialect : Dialect := .csv) : Option Rows := do
  let rows ← Internal.scan wire dialect
  if rowsOK rows dialect then some rows else none

/-- Quote every field and use CRLF after every row, checking representability. -/
def encode (rows : Rows) (dialect : Dialect := .csv) : Option Bytes :=
  if rowsOK rows dialect then some (render rows dialect.separator) else none

end Silmaril.Formats.Csv.Utf8
