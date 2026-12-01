module

public import Silmaril.Prelude.KLBytes.Defs
public import Silmaril.Formats.JsonDemo.Defs

/-!
# JSON Lines records over measured bytes

`parse cfg t` reads a JSON Lines / NDJSON document `t : KLBytes` record by record. It parses
each record with the RFC 8259 JSON demo parser `JsonDemo.parse`, and reports each value or the
first error together with its physical line and absolute byte offsets.

The byte language of these dialects, with every policy choice spelled out, is
`Silmaril.Formats.JsonLines.frameLang` (`JsonLines.Defs`). This module is an executable reader.
It reuses the vocabulary of that module but checks content with `JsonDemo.parse` rather than
with `JsonBytes.language`, and no equivalence between the two is claimed.

## Physical lines

Lines are the lines of `KLBytes`: zero-based, split at every LF (`0A`) and only at LF. Line
`i` starts at `t.lineStart? i`, and there are `t.lineCount = t.lfCount + 1` of them. `lines`
finds them all in one pass over the bytes. Each line's content excludes its LF. It is exactly
the `KLBytes.slice` of `t` starting at the line start (`Thms`: `lineStart?_of_mem_lines`,
`content_of_mem_lines`). Lines are not found by calling `lineStart?` once per line, which would
rescan from offset 0 each time.

## Records

Each physical line is one of these:

* **The end of input.** The last line is not followed by LF. If it is empty, it is not a record.
  So empty input has zero records, and a final LF does not create a phantom empty record after it.
* **Missing final newline.** The last line is nonempty and `cfg.requireFinalNewline` holds.
  This is the error `missingFinalNewline`, at offset `t.byteCount` (EOF).
* **Blank.** The content is empty or exactly one CR (`0D`), as in `LF LF` or `CR LF CR LF`. This
  is the error `blankLine` at the line start, unless `cfg.skipBlankLines` opts in to skipping it.
  A whitespace-only line such as `20 0A` is not blank. It goes to the JSON parser, which rejects
  it with `expectedValue` at the record's EOF.
* **A record.** Otherwise the whole content goes to `JsonDemo.parse`. That includes leading or
  trailing JSON whitespace and, in CRLF input, the CR before the LF. JSON whitespace includes CR,
  so CRLF and LF framing give the same values. The record's EOF, where `JsonDemo` reports syntax
  errors at end of input, is the boundary just before the LF (or EOF of the document).

Reading stops at the first error in line order. Records keep their physical line index and
start offset. The reader works on a whole document in memory: it is not a resumable stream
parser.

## Offsets

A `JsonDemo` error offset is relative to the record bytes passed to it. `Error` keeps that
original relative error (`ErrorKind.json`) and adds the physical `line`, the absolute
`recordStart` (= `t.lineStart? line`) and the absolute document `offset`, which is
`recordStart + relative offset` for lexical errors and for syntax errors, EOF included
(`Thms`: `parse_error_offset`).

## Dialects

* `Config.strict` (jsonlines.org, `jsonlines`): final LF optional; blank lines are errors.
* `Config.ndjson` (the ndjson-spec README, `ndjson-spec`): every record must end with LF, and
  blank lines are errors. This is the writer side of NDJSON. The spec lets parsers skip empty
  lines; for that, use `{ Config.ndjson with skipBlankLines := true }`.
* `Config.compatible`: final LF optional, and blank lines (empty or a single CR) are skipped.

Caveats, in every configuration:

* **CR.** NDJSON says texts "MUST NOT contain … carriage returns". This reader does not enforce
  that: a CR anywhere outside a string is JSON whitespace. Inside a string, a raw CR is a control
  character, which the JSON lexer rejects. A lone CR is never a line terminator.
* **Bytes and encoding.** Framing is on bytes. Each record must be UTF-8 inside strings, as
  `JsonDemo` checks. Outside strings, any byte that is not JSON syntax is a lexical error. A
  byte-order mark is therefore rejected (at the start of a record, or anywhere else). Bytes
  above `7F` never act as separators.
* **Content.** The content parser is the RFC 8259 *demo* (`JsonDemo`), not a validated full
  implementation. Numbers keep their spelling, duplicate object names are kept, and nesting is
  bounded only by fuel derived from the record length.
* **Lean-NDJSON.** The lean4export decoder (`Silmaril.Formats.LeanNDJSON.Decode`) frames lines
  like `Config.strict`, except that it rejects empty input (metadata is required) and numbers
  lines from 1. That decoder parses records with `Json.parseInteger?`, not with this reader, and
  this module does not change it.

References (`references.bib`): `jsonlines`, `ndjson-spec`, `rfc8259`.
-/

@[expose] public section

namespace Silmaril.Formats.JsonLines.Records

open Silmaril.Formats

/-- How to frame records. -/
structure Config where
  /-- Whether the last record must be followed by LF (NDJSON writer rule). -/
  requireFinalNewline : Bool
  /-- Whether blank lines (empty, or exactly one CR) are skipped rather than rejected. -/
  skipBlankLines : Bool
  deriving DecidableEq, Repr

/-- jsonlines.org: final LF optional, blank lines rejected. -/
def Config.strict : Config := ⟨false, false⟩

/-- NDJSON as written: final LF required, blank lines rejected. -/
def Config.ndjson : Config := ⟨true, false⟩

/-- A lenient reader: final LF optional, blank lines skipped. -/
def Config.compatible : Config := ⟨false, true⟩

/-- One physical line of the input. -/
structure Line where
  /-- The zero-based line index (the number of LFs before it). -/
  index : Nat
  /-- The absolute offset of its first byte. -/
  start : Nat
  /-- Its bytes, excluding the terminating LF. -/
  content : List UInt8
  /-- Whether an LF follows it. Only the last line has none. -/
  terminated : Bool
  deriving DecidableEq, Repr

/-- The physical lines of the bytes `rest`, in one pass. The current line has index `index`,
starts at `start`, and its bytes so far are `cur`, reversed. Finished lines are in `acc`,
reversed. -/
def linesLoop : List UInt8 → (index start : Nat) → (cur : List UInt8) → (acc : List Line) →
    List Line
  | [], index, start, cur, acc => (⟨index, start, cur.reverse, false⟩ :: acc).reverse
  | b :: bs, index, start, cur, acc =>
    if b == 0x0A then
      linesLoop bs (index + 1) (start + cur.length + 1) [] (⟨index, start, cur.reverse, true⟩ :: acc)
    else linesLoop bs index start (b :: cur) acc

/-- All `t.lineCount` physical lines of `t`, in order. -/
def lines (t : KLBytes) : List Line := linesLoop t.toBytes.toList 0 0 [] []

/-- A parsed record. -/
structure Record where
  /-- The physical line it is on. -/
  line : Nat
  /-- The absolute offset of the line start. -/
  start : Nat
  value : JsonDemo.Value
  deriving BEq, Repr

inductive ErrorKind where
  /-- A blank line without `skipBlankLines`. -/
  | blankLine
  /-- A nonempty last line without LF under `requireFinalNewline`. -/
  | missingFinalNewline
  /-- `JsonDemo.parse` rejected the record. Its offset is relative to the record start. -/
  | json (error : JsonDemo.Error)
  deriving BEq, Repr

/-- The first error, located in the document. -/
structure Error where
  kind : ErrorKind
  /-- The physical line. -/
  line : Nat
  /-- The absolute offset of the line start. -/
  recordStart : Nat
  /-- The absolute document offset of the error. -/
  offset : Nat
  deriving BEq, Repr

/-- The offset `JsonDemo` reports, relative to the bytes it was given. -/
def jsonOffset : JsonDemo.Error → Nat
  | .lex e => e.offset
  | .syntax e => e.offset

/-- Blank lines: empty, or exactly one CR. -/
def blank (content : List UInt8) : Bool := content == [] || content == [0x0D]

/-- What one line contributes: nothing, a record, or an error. `eof` is the document length. -/
def classify (cfg : Config) (eof : Nat) (l : Line) : Except Error (Option Record) :=
  if !l.terminated && l.content.isEmpty then .ok none
  else if !l.terminated && cfg.requireFinalNewline then
    .error ⟨.missingFinalNewline, l.index, l.start, eof⟩
  else if blank l.content then
    if cfg.skipBlankLines then .ok none else .error ⟨.blankLine, l.index, l.start, l.start⟩
  else match JsonDemo.parse l.content with
    | .ok v => .ok (some ⟨l.index, l.start, v⟩)
    | .error e => .error ⟨.json e, l.index, l.start, l.start + jsonOffset e⟩

/-- Classify lines in order, stopping at the first error. -/
def parseLines (cfg : Config) (eof : Nat) : List Line → List Record → Except Error (List Record)
  | [], acc => .ok acc.reverse
  | l :: ls, acc =>
    match classify cfg eof l with
    | .error e => .error e
    | .ok none => parseLines cfg eof ls acc
    | .ok (some r) => parseLines cfg eof ls (r :: acc)

/-- **Read a JSON Lines / NDJSON document**: its records in order, or the first error. -/
def parse (cfg : Config) (t : KLBytes) : Except Error (List Record) :=
  parseLines cfg t.byteCount (lines t) []

/-- The values alone. -/
def parseValues (cfg : Config) (t : KLBytes) : Except Error (List JsonDemo.Value) :=
  (parse cfg t).map (·.map Record.value)

end Silmaril.Formats.JsonLines.Records

end
