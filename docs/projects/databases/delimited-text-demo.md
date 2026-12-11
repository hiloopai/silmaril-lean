# Bounded incremental CSV/TSV demo

`Silmaril.Formats.Delimited` reads comma- or tab-separated text one byte at a
time. Its state holds only the record being read, and both buffers have
configured bounds. It depends only on Lean core and `Silmaril.Prelude.KLBytes`.
It is separate from the RFC 4180 wire profile in `Silmaril.Formats.Csv`
([rfc4180-csv.md](../formats/rfc4180-csv.md)) and does not change it.

| Import | Entry points |
| --- | --- |
| `Silmaril.Formats.Delimited.Defs` | `step : Config → State → UInt8 → Except Error (State × Option Record)`, `feed` (one chunk), `finish` (end of input), `parse`/`parseRows` (whole input), `feedKBytes`/`parseKLBytes` (leaf by leaf). |
| `Silmaril.Formats.Delimited.Thms` | `feed_append`, `parse_append`, `feedKBytes_eq`, `parseKLBytes_eq`, `init_bounded`, `step_bounded`, `feed_bounded`. |

```lean
import Silmaril.Formats.Delimited.Defs

open Silmaril.Formats.Delimited

#eval parseRows .csv ("a,\"b\nc\"\r\n\"x\"\"y\",".toUTF8.data.toList)
#eval parse .tsv ("a\tb\rc".toUTF8.data.toList)
```

The first gives two records: `a` and `b LF c`, then `x"y` and an empty
trailing field. The second gives `.error ⟨.loneCR, 3, 0⟩`.

## Dialects

A `Config` chooses the delimiter (`comma` = `2C`, `tab` = `09`) and the quoting
rule. The four presets are:

| Preset | Delimiter | Quoting |
| --- | --- | --- |
| `Config.csv` | comma | `doubled` |
| `Config.csvLiteral` | comma | `literal` |
| `Config.tsv` | tab | `literal` |
| `Config.tsvQuoted` | tab | `doubled` |

The configuration also sets `rowWidth` (`ragged` by default, or `uniform`) and
`skipBlankLines` (off by default). It also sets `maxFieldBytes` (default 4096)
and `maxFields` (default 256).

The module header in `Defs.lean` states the complete rules. In summary:

- **Bytes.** The delimiter, LF, CR and (when `doubled`) `"` are the only
  special bytes. All of them are ASCII, so UTF-8 sequences never split and
  bytes at or above `80` are always data. Fields are raw bytes. They are not
  validated as UTF-8 and are not trimmed. The only unescaping is `""` → `"`.
  A BOM is data in the first field.
- **Separators.** Outside quotes a record ends at LF or CR LF, which may be
  mixed. Each record reports `Ending.lf`, `.crlf` or `.eof`. A CR not followed
  by LF outside quotes is `loneCR` at that CR.
- **Records.** Empty input has zero records. A final separator does not open a
  record, so there is no phantom record. A last record without a separator is
  accepted as `.eof`. A blank line is one empty field unless
  `skipBlankLines`. Delimiters always separate, so `a,,b,` has four fields.
- **`doubled` quoting.** `"` opens a quoted field only as the first byte of a
  field (`a"b` is data). Inside quotes the delimiter, LF and CR are data and
  CR LF is kept verbatim. `""` is one quote. After the closing quote only the
  delimiter, LF, CR LF or end of input may follow. Anything else is
  `afterClosingQuote` at that byte. End of input inside quotes is
  `unterminatedQuote` at the opening quote.
- **`literal` quoting.** `"` is data. Fields cannot contain the delimiter, CR
  or LF, and there are no escapes. A backslash is data.
- **Width.** `uniform` takes the first record's width. A later record of
  another width is `widthMismatch expected actual`, reported at that record's
  first byte.
- **Bounds.** A field byte beyond `maxFieldBytes` is `fieldTooLong` at that
  byte. A delimiter that would open field `maxFields + 1` is `tooManyFields`
  at the delimiter.

Every error offset is an absolute zero-based offset into the concatenated
input. `Error.record` is the zero-based index the failing record would have.

The reader never splits text into physical lines first: in the quoted
dialects an LF inside quotes is data. For the same reason there is no
single-line entry point. To read one record, call `parse` on its bytes.

RFC 4180 and the IANA `text/tab-separated-values` registration are the
background for these choices. No configuration claims compliance with either,
or agreement with any other CSV or TSV implementation.
[RFC 4180](https://www.rfc-editor.org/rfc/rfc4180) ·
[IANA text/tab-separated-values](https://www.iana.org/assignments/media-types/text/tab-separated-values)

## Incremental reading and bounds

`step` returns a record when the byte that completes it arrives (the LF of
the separator), not before. `finish` completes a last unterminated record.
`feed_append` proves that splitting input into chunks never changes the
result, and `parse_append` applies this to whole inputs. `feedKBytes` feeds
each leaf of a `KBytes` tree as one chunk. `feedKBytes_eq` and
`parseKLBytes_eq` show this is `feed`/`parse` on `toList`. The adapter does
not use the LF cache of `KLBytes`, because LFs inside quotes are data. It
does not rescan any bytes.

`State.Bounded cfg s` says that the partial field has at most
`maxFieldBytes` bytes, at most `maxFields` fields are buffered, and the cached
counts are the true lengths. `init_bounded`, `step_bounded` and
`feed_bounded` show that every successful run preserves this and advances
`State.offset` by exactly the bytes consumed. Completed records belong to the
caller. `parse` collects them all, and `feed` returns one chunk's worth.

## Checks

From the repository root with the pinned Lean toolchain:

```sh
lake build --wfail Silmaril.Formats.Delimited.Thms Silmaril.Formats.Delimited.Tests
```

`Tests.lean` has 54 `example`s, each closed by `rfl` (kernel reduction).
Together they cover all four presets on these cases:

- empty input, LF, CR LF and mixed separators, a missing final separator,
  and a lone CR mid-input and at end of input;
- blank lines kept and skipped, quoted-empty versus blank, and lone-delimiter
  lines;
- empty and trailing fields, and ragged versus uniform width;
- in the quoted presets: delimiters, LF, CR LF and CR inside quotes, doubled
  quotes, a mid-field quote, every after-closing-quote edge, and unterminated
  quotes;
- in the literal presets: quotes as data, newlines after a quote, and
  backslashes;
- multi-byte UTF-8, a BOM, invalid UTF-8 and spaces;
- both bounds;
- chunked input split inside quotes, inside a quote pair and between CR and
  LF, and the `KLBytes` adapter with CR and LF in different leaves.

## Not modeled

- **Bytes and syntax.** There is no other delimiter, quote character or
  escape character. There are no comments, no header row and no
  space-trimming. There is no UTF-8 validation or BOM stripping, and no
  backslash escapes of the "linear TSV" kind.
- **Separators.** CR alone is never a separator.
- **Writing.** There is no writer and no round-trip law.
- **Proof scope.** There is no grammar or specification relating `parse` to
  an independent relation, as `Csv.Parses` does for the RFC 4180 profile.
  The laws cover chunking, the adapter and bounds. The examples cover the
  semantics.
- **Runtime.** `feed` is not tail-recursive and returns a list per chunk. It
  is a demo, not a tuned streaming reader.
