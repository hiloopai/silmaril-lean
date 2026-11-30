module

public import Silmaril.Prelude.Bytes.Format.Defs

/-! # RFC 4180 CSV over bytes

Rows contain one or more uninterpreted byte fields. The profile uses the ASCII
`TEXTDATA` and quoted-field productions from RFC 4180 §2, CRLF record separators,
and an optional final CRLF. The empty file denotes zero rows. A CRLF by itself
terminates a row containing one empty field. Row widths may differ, and commas
always separate fields, including an empty field after a final comma.
-/

@[expose] public section

namespace Silmaril.Formats.Csv

abbrev Bytes := List UInt8
abbrev Field := Bytes
abbrev Row := List Field
abbrev Rows := List Row

/-- Record terminators recognized outside quotes. Each mode requires its exact bytes. -/
inductive RecordEnding where
  | crlf
  | lf

namespace Internal

def quote : UInt8 := 0x22
def comma : UInt8 := 0x2C
def cr : UInt8 := 0x0D
def lf : UInt8 := 0x0A

/-- The `TEXTDATA` character class from RFC 4180 §2. -/
def textData (b : UInt8) : Bool :=
  (0x20 ≤ b && b ≤ 0x21) || (0x23 ≤ b && b ≤ 0x2B) || (0x2D ≤ b && b ≤ 0x7E)

/-- Bytes other than quotes that may appear literally inside a quoted field. -/
def quotedData (b : UInt8) : Bool := textData b || b == comma || b == cr || b == lf

def fieldData (b : UInt8) : Bool := b == quote || quotedData b

/-- The byte alphabet for the shared delimiter scanner. The UTF-8 caller
    checks the actual encoding of each unescaped field. -/
inductive Alphabet where
  | ascii
  | utf8Bytes
  | delimited (separator quoteByte : UInt8)

@[simp] def Alphabet.separator : Alphabet → UInt8
  | .ascii | .utf8Bytes => comma
  | .delimited separator _ => separator

def Alphabet.quoteByte : Alphabet → UInt8
  | .ascii | .utf8Bytes => quote
  | .delimited _ quoteByte => quoteByte

@[simp] theorem Alphabet.quoteByte_ascii : Alphabet.ascii.quoteByte = quote := rfl
@[simp] theorem Alphabet.quoteByte_utf8Bytes : Alphabet.utf8Bytes.quoteByte = quote := rfl

def bareData : Alphabet → UInt8 → Bool
  | .ascii => textData
  | .utf8Bytes => fun b => textData b || decide (0x80 ≤ b)
  | .delimited separator quoteByte => fun b =>
      b != separator && b != quoteByte &&
        ((0x20 ≤ b && b ≤ 0x7E) || decide (0x80 ≤ b))

def quotedDataFor (alphabet : Alphabet) (b : UInt8) : Bool :=
  bareData alphabet b || b == alphabet.separator || b == cr || b == lf

def fieldDataFor (alphabet : Alphabet) (b : UInt8) : Bool :=
  b == alphabet.quoteByte || quotedDataFor alphabet b

@[simp] theorem bareData_ascii : bareData .ascii = textData := rfl
@[simp] theorem quotedDataFor_ascii : quotedDataFor .ascii = quotedData := rfl
@[simp] theorem fieldDataFor_ascii : fieldDataFor .ascii = fieldData := rfl

/-- Double every occurrence of the selected quote byte. -/
def escape : Field → (quoteByte : UInt8 := quote) → Bytes
  | [], _ => []
  | b :: rest, quoteByte =>
    if b = quoteByte then quoteByte :: quoteByte :: escape rest quoteByte else b :: escape rest quoteByte

def quoteField (field : Field) (quoteByte : UInt8 := quote) : Bytes :=
  quoteByte :: escape field quoteByte ++ [quoteByte]

end Internal

open Internal

/-- The canonical record terminator written after each row. -/
def RecordEnding.bytes : RecordEnding → Bytes
  | .crlf => [cr, Internal.lf]
  | .lf => [Internal.lf]

/-- Field contents and arities representable by the wire profile. -/
def WellFormed (rows : Rows) : Prop :=
  ∀ row ∈ rows, row ≠ [] ∧ ∀ field ∈ row, field.all fieldData = true

/-- The unquoted and quoted field productions. -/
inductive FieldWire : Bytes → Field → Prop where
  | bare {field : Field} (ok : field.all textData = true) : FieldWire field field
  | quoted {field : Field} (ok : field.all fieldData = true) : FieldWire (quoteField field) field

/-- A nonempty sequence of rows, with the first row given separately. The
    grammar builds from the first field and distinguishes commas, CRLF
    separators, and the optional last CRLF. -/
inductive Records : Bytes → Row → Rows → Prop where
  | last {wire : Bytes} {field : Field} : FieldWire wire field → Records wire [field] []
  | terminated {wire : Bytes} {field : Field} :
      FieldWire wire field → Records (wire ++ [cr, lf]) [field] []
  | moreFields {wire tail : Bytes} {field : Field} {row : Row} {rows : Rows} :
      FieldWire wire field → Records tail row rows →
      Records (wire ++ comma :: tail) (field :: row) rows
  | moreRows {wire tail : Bytes} {field : Field} {row : Row} {rows : Rows} :
      FieldWire wire field → tail ≠ [] → Records tail row rows →
      Records (wire ++ cr :: lf :: tail) [field] (row :: rows)

/-- The whole-file grammar with the empty-input convention. -/
inductive Parses : Bytes → Rows → Prop where
  | empty : Parses [] []
  | records {wire : Bytes} {row : Row} {rows : Rows} :
      wire ≠ [] → Records wire row rows → Parses wire (row :: rows)

/-- Reuse the byte-format interface for the wire relation. -/
def format : ByteFormat Rows := ⟨"csv-rfc4180-ascii", Parses⟩

namespace Internal

/-- The unconsumed suffix is no longer than the input. -/
structure ParsedField (input : Bytes) where
  field : Field
  rest : Bytes
  rest_le : rest.length ≤ input.length

/-- Read the contents and closing quote after the opening quote. -/
def readQuoted : (input : Bytes) → (alphabet : Alphabet := .ascii) → Option (ParsedField input)
  | [], _ => none
  | b :: bs, alphabet =>
    if b = alphabet.quoteByte then
      match bs with
      | [] => some ⟨[], [], by simp⟩
      | c :: cs =>
        if c = alphabet.quoteByte then (readQuoted cs alphabet).map fun p => ⟨c :: p.field, p.rest, by
          have := p.rest_le
          simp only [List.length_cons]; omega⟩
        else some ⟨[], c :: cs, by simp⟩
    else if quotedDataFor alphabet b then (readQuoted bs alphabet).map fun p => ⟨b :: p.field, p.rest, by
      have := p.rest_le
      simp only [List.length_cons]; omega⟩
    else none

/-- Read a field candidate and leave its suffix for delimiter validation. -/
def readField (input : Bytes) (alphabet : Alphabet := .ascii) : Option (ParsedField input) :=
  match input with
  | [] => some ⟨[], [], Nat.le_refl _⟩
  | b :: bs =>
    if b = alphabet.quoteByte then (readQuoted bs alphabet).map fun p => ⟨p.field, p.rest, by
      exact Nat.le_trans p.rest_le (Nat.le_succ _)⟩
    else some ⟨(b :: bs).takeWhile (bareData alphabet), (b :: bs).dropWhile (bareData alphabet),
      (List.dropWhile_sublist (bareData alphabet)).length_le⟩

/-- Consume a record terminator from the nonempty suffix left by a field. -/
def readRecordEnd (ending : RecordEnding) (b : UInt8) (bs : Bytes) :
    Option {rest : Bytes // rest.length ≤ bs.length} :=
  match ending with
  | .lf => if b = lf then some ⟨bs, Nat.le_refl _⟩ else none
  | .crlf =>
    if b = cr then
      match bs with
      | c :: rest => if c = lf then some ⟨rest, Nat.le_succ _⟩ else none
      | [] => none
    else none

/-- Finish a row and the following rows. An empty input here is an empty field. -/
def readRecords (input : Bytes) (alphabet : Alphabet := .ascii)
    (ending : RecordEnding := .crlf) : Option (Row × Rows) := do
  let p ← readField input alphabet
  have _bound := p.rest_le
  match _h : p.rest with
  | [] => pure ([p.field], [])
  | b :: bs =>
    if b = alphabet.separator then
      let (row, rows) ← readRecords bs alphabet ending
      pure (p.field :: row, rows)
    else
      let suffix ← readRecordEnd ending b bs
      have _suffixBound := suffix.property
      match _hr : suffix.val with
      | [] => pure ([p.field], [])
      | d :: ds =>
        let (row, rows) ← readRecords (d :: ds) alphabet ending
        pure ([p.field], row :: rows)
termination_by input.length
decreasing_by all_goals simp_all only [List.length_cons]; omega

def renderRow : Row → (separator : UInt8 := comma) → (ending : RecordEnding := .crlf) →
    (quoteByte : UInt8 := quote) → Bytes
  | [], _, _, _ => []
  | [field], _, ending, quoteByte => quoteField field quoteByte ++ ending.bytes
  | field :: next :: rest, separator, ending, quoteByte =>
    quoteField field quoteByte ++ separator :: renderRow (next :: rest) separator ending quoteByte

def render (rows : Rows) (separator : UInt8 := comma) (ending : RecordEnding := .crlf)
    (quoteByte : UInt8 := quote) : Bytes :=
  rows.flatMap (renderRow · separator ending quoteByte)

end Internal

/-- Decode one complete CSV file. Reject malformed fields or record separators. -/
def decode : Bytes → Option Rows
  | [] => some []
  | b :: bs => (readRecords (b :: bs)).map fun (row, rows) => row :: rows

/-- Encode ASCII field data with every field quoted and every row terminated
    by CRLF. Reject empty rows and unrepresentable field bytes. -/
def encode (rows : Rows) : Option Bytes :=
  if rows.all (fun row => !row.isEmpty && row.all (·.all fieldData)) then some (render rows)
  else none

end Silmaril.Formats.Csv
