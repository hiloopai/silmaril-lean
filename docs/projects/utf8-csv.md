# UTF-8 CSV and TSV wire profiles

`Silmaril.Formats.Csv.Utf8` extends the strict ASCII CSV codec with non-ASCII UTF-8 field data
and a selectable field separator. Its default `Dialect.csv` uses the comma,
double quotes, doubled quotes and CRLF from RFC 4180 §2. This preset expands
§2's ASCII `TEXTDATA` and selects UTF-8 for the
`text/csv` charset parameter described in §3. UTF-8 well-formedness follows
RFC 3629 §§3–4. [Strict ASCII CSV profile](rfc4180-csv.md) · [RFC 4180](https://www.rfc-editor.org/rfc/rfc4180.html#section-2)
· [RFC 4180 §3](https://www.rfc-editor.org/rfc/rfc4180.html#section-3)
· [RFC 3629](https://www.rfc-editor.org/rfc/rfc3629.html#section-3)

- `Dialect.tsv` uses tab as the separator and the same quoting and CRLF
  framing. `Dialect.ofSeparator` validates a runtime byte as tab or printable
  ASCII other than double quote. CR, LF, NUL, DEL and non-ASCII bytes are
  rejected as separators.
- Bare fields admit printable ASCII except the separator and double quote,
  plus well-formed UTF-8 encodings of non-ASCII scalars. Quoted fields also
  admit the selected separator, doubled double quotes, CR and LF. Tab is
  field data inside quotes under the TSV preset. Comma is ordinary field
  data when another separator is selected. Backslash is an ordinary byte.
- Decoding checks UTF-8 in each unescaped field. Overlong sequences, surrogate
  encodings, out-of-range scalars, stray continuation bytes and truncated
  sequences are rejected. A sequence cannot span a field or record boundary.
- The codec preserves cell bytes without Unicode normalization. An initial
  UTF-8 BOM (`EF BB BF`) is kept as U+FEFF in the first field. [RFC 3629 §6](https://www.rfc-editor.org/rfc/rfc3629.html#section-6)
- CRLF separates records outside quotes, with an optional final CRLF. Zero
  bytes represent zero rows. A lone CRLF or a quoted empty field represents
  one row containing one empty field. A trailing separator adds an empty field,
  and ragged rows retain their distinct widths.
- Encoding validates the same field alphabet and UTF-8, quotes every field,
  and ends each emitted row with CRLF. Zero-field rows are rejected.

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
field. The typed laws additionally assume parse-after-print or
print-after-parse for the supplied cell codecs, respectively.
`decode_eq_ascii` and `encode_eq_ascii` cover the default CSV preset on
ASCII input, including rejection. [Lexical laws](../../Silmaril/Formats/Csv/Utf8/Thms.lean) · [Typed laws](../../Silmaril/Formats/Csv/Typed/Utf8/Thms.lean)

The selectable dialects cover one-byte separators with CRLF and doubled
double quotes. LF-only record framing, alternative quote or escape policies,
multi-byte delimiters, and dialect detection are outside this profile.
Bounded reads, named-table wrappers and direct Arrow/Parquet adapters use
the default CSV profile.

The independent fixture harness pins CPython 3.13.5
(`6cb20a219a860eaf687b2d968b41c480c7461909`). It compares Lean and
Python reader results and canonical writer bytes for the shared subset, using
strict UTF-8, `newline=""`, doubled quotes, `QUOTE_ALL` and CRLF.
Malformed-byte fixtures are checked against Python's strict UTF-8 decoder
and the Lean wire decoder. Lean guards cover the bare-CRLF empty-field
convention, LF-only rejection, and separator validation. The CSV fixture
harness also compares tab and semicolon fixtures with CPython.
[CPython `_csv.c`](https://github.com/python/cpython/blob/6cb20a219a860eaf687b2d968b41c480c7461909/Modules/_csv.c) · [CSV and dialect fixtures](../../tests/formats/csv/fixtures.json)

```sh
lake build --wfail +Silmaril.Formats.Csv.Utf8.Tests +Silmaril.Formats.Csv.Typed.Utf8.Tests
python3 -I scripts/csv-utf8-oracle/check.py
python3 -I tests/formats/csv/check_fixtures.py
```
