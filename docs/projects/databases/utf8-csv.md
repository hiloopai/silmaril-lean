# UTF-8 CSV and TSV wire profiles

`Silmaril.Formats.Csv.Utf8` extends the strict ASCII CSV codec with non-ASCII UTF-8 field data
and selectable field separators, record terminators, and quote bytes. Its default `Dialect.csv` uses the comma,
double quotes, doubled quotes and CRLF from RFC 4180 §2. This preset expands
§2's ASCII `TEXTDATA` and selects UTF-8 for the
`text/csv` charset parameter described in §3. UTF-8 well-formedness follows
RFC 3629 §§3–4. [Strict ASCII CSV profile](../formats/rfc4180-csv.md) · [RFC 4180](https://www.rfc-editor.org/rfc/rfc4180.html#section-2)
· [RFC 4180 §3](https://www.rfc-editor.org/rfc/rfc4180.html#section-3)
· [RFC 3629](https://www.rfc-editor.org/rfc/rfc3629.html#section-3)

- `Dialect.tsv` uses tab as the separator and the same quoting and CRLF
  framing. `Dialect.ofSeparator` validates a runtime byte as tab or printable
  ASCII other than double quote. CR, LF, NUL, DEL and non-ASCII bytes are
  rejected as separators.
- `Dialect.withQuote` selects a quote byte and returns `none` for a byte
  outside printable ASCII (`0x20` through `0x7E`) or equal to the separator.
  For example, `Dialect.csv.withQuote 0x27` selects apostrophe. The separator
  and record terminator carry through. The separator validator reserves double
  quote even when another quote is selected.
- Bare fields admit printable ASCII except the separator and active quote,
  plus well-formed UTF-8 encodings of non-ASCII scalars. Quoted fields also
  admit the selected separator, doubled active quotes, CR and LF. The active
  quote opens a field only at its start. A closing quote must be followed by
  the separator, the selected terminator, or end of input. Double quote is
  ordinary field data when another quote is active. Backslash has no special
  escape role.
- Decoding checks UTF-8 in each unescaped field. Overlong sequences, surrogate
  encodings, out-of-range scalars, stray continuation bytes and truncated
  sequences are rejected. A sequence cannot span a field or record boundary.
- The codec preserves cell bytes without Unicode normalization. An initial
  UTF-8 BOM (`EF BB BF`) is kept as U+FEFF in the first field. [RFC 3629 §6](https://www.rfc-editor.org/rfc/rfc3629.html#section-6)
- Set `recordEnding := .lf` on any UTF-8 dialect to read and write LF
  records, for example `{ Dialect.tsv with recordEnding := .lf }`.
  The LF mode rejects every unquoted CR, including CRLF and mixed
  LF/CRLF records. The default CRLF mode rejects bare LF and bare CR
  outside quotes. Both modes preserve quoted CR, LF and CRLF byte for byte.
- Input may omit the final record terminator. Zero bytes represent zero
  rows. A lone selected terminator or a quoted empty field represents one
  row containing one empty field. A terminating line break adds no new row.
  An additional line break represents an empty record. A trailing field
  separator adds an empty field, and ragged rows retain their distinct widths.
- Encoding validates the same field alphabet and UTF-8, quotes every field,
  and writes the selected terminator after every row. Zero-field rows are rejected.

Pass the selected dialect as the final argument to `Utf8.decode` and
`Utf8.encode`, or to `Typed.Utf8.decode` and `Typed.Utf8.encode` to work
with the generic ordered nullable `Scan.Table`. The typed entry points
check the header and widths against an explicit schema and use the caller's
cell codecs. They distinguish null (`N`), present empty text (`T`), and
present literal text `N` (`TN`). Empty lexical fields remain empty byte
strings. [Typed table contract](typed-utf8-csv.md)

`Silmaril.Formats.Csv.Utf8.Thms` exports `encode_eq_none_iff` for the writer
domain, `decode_encode` for exact lexical round trips, `encode_of_decode`
for canonical re-encoding, and `decode_fields_utf8` for every decoded
field. These laws apply to every validated quote and separator in either
framing mode. The typed laws additionally assume parse-after-print or
print-after-parse for the supplied cell codecs, respectively.
`decode_eq_ascii` and `encode_eq_ascii` cover the default CSV preset on
ASCII input, including rejection. [Lexical laws](../../../Silmaril/Formats/Csv/Utf8/Thms.lean) · [Typed laws](../../../Silmaril/Formats/Csv/Typed/Utf8/Thms.lean)

`Internal.readRecordEnd_iff` checks the exact boundary bytes of either mode.
`Typed.Utf8.Bounded.decode_ok_iff` gives the same ordered table as complete
decoding on success within the row cap for the selected dialect.
[Boundary law](../../../Silmaril/Formats/Csv/Thms.lean) · [Bounded typed contract](typed-utf8-csv.md#opt-in-row-budgeted-decoding)

The named-table wrappers and direct Arrow/Parquet adapters use default CSV.
Quote-disabled operation, separate escape bytes such as backslash, other
escape rules, multi-byte field delimiters, and dialect detection are outside
this profile.

The independent fixture harness pins CPython 3.13.5
(`6cb20a219a860eaf687b2d968b41c480c7461909`). It compares Lean and
Python reader results and canonical writer bytes for the shared subset, using
strict UTF-8, `newline=""`, doubled quotes, `QUOTE_ALL` and the selected
quote byte and writer terminator. The alternate quote fixtures use
apostrophe with CRLF CSV and pipe with LF TSV. CPython's reader accepts CR, LF and CRLF as record
boundaries even when given a specific `lineterminator`. The harness checks
that the LF profile rejects mixed terminators and bare CR that CPython accepts.
It also checks that Lean rejects the active quote in the middle of a bare
field where CPython retains it as a literal byte.
Malformed-byte fixtures are checked against Python's strict UTF-8 decoder
and the Lean wire decoder. Lean guards cover the single empty-field
convention for a bare terminator, which CPython reads as a zero-field row.
[CPython `_csv.c`](https://github.com/python/cpython/blob/6cb20a219a860eaf687b2d968b41c480c7461909/Modules/_csv.c) · [UTF-8 dialect fixtures](../../../scripts/csv-utf8-oracle/fixtures.json) · [CSV regressions](../../../tests/formats/csv/fixtures.json)

```sh
lake build --wfail +Silmaril.Formats.Csv.Utf8.Tests +Silmaril.Formats.Csv.Typed.Utf8.Tests
python3 -I scripts/csv-utf8-oracle/check.py
python3 -I tests/formats/csv/check_fixtures.py
```
