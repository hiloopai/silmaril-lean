# Token-partition manifests for JSON and JSON Lines

This is a pilot that relates untrusted token manifests to the bytes they describe, for
JSON, JSONC and JSON Lines. It adds no generic Lean types. It only uses APIs that have
already landed on main:

- `Span.Absolute` and `Span.Relative`
- `KBytes`, including `sameBytes` and `toList_eq_of_sameBytes`
- `Machine.HDD.File`
- the proven reader `Formats.JsonWire.parseCst?`

The generic representation and checkers are the subject of draft
[#7452](https://github.com/hiloopai/silmaril-lean/pull/7452); see
[Integration](#integration).

| Part | Path |
| --- | --- |
| Producer and untrusted checker (Python, standard library) | [`tools/json-partition/json_partition.py`](../../tools/json-partition/json_partition.py) |
| Fixtures | [`tools/json-partition/fixtures`](../../tools/json-partition/fixtures) |
| Generator tests | [`tests/tools/json-partition`](../../tests/tools/json-partition/test_json_partition.py) |
| JSON, JSONC, JSON Lines, edit reuse, `KBytes` ropes | [`Formats.JsonWire.Manifest.Examples`](../../Silmaril/Formats/JsonWire/Manifest/Examples.lean) |
| A 512-byte page image with a straddling token | [`Machine.HDD.JsonManifest.Examples`](../../Silmaril/Machine/HDD/JsonManifest/Examples.lean) |

```sh
python3 tools/json-partition/json_partition.py generate tools/json-partition/fixtures/tiny.jsonl \
  --format jsonl --inline-bytes -o tiny.manifest.json
python3 tools/json-partition/json_partition.py check tiny.manifest.json tools/json-partition/fixtures/tiny.jsonl
python3 tools/json-partition/json_partition.py pages tiny.manifest.json --page-size 512   # sidecar cut facts
python3 tools/json-partition/json_partition.py pack tiny.manifest.json tools/json-partition/fixtures/tiny.jsonl --budget 64
python3 tools/json-partition/json_partition.py lean --check     # the Lean data blocks are current
python3 -I tests/tools/json-partition/test_json_partition.py
lake build --wfail +Silmaril.Formats.JsonWire.Manifest.Examples +Silmaril.Machine.HDD.JsonManifest.Examples
```

The workflow [`json-partition.yml`](../../.github/workflows/json-partition.yml) runs
`lean --check` and the generator tests on a sparse clean checkout. It runs for pull requests and main pushes
that touch the tool, its tests, this page or either Lean example. The main CI builds the Lean
examples.
`ci-lean.yml` lists the workflow, the tool and its tests in `SCOPE_WORKFLOW_EXCLUSIONS`.
Lake reads none of them, so changing them selects no Lean target. The two generated Lean
examples stay in Lake scope.

## Manifest, version 0

The manifest is one JSON object. With `generate --jsonl`, the same rows are written as JSON
Lines with a `table` field instead. The field names follow the v0 shared with the ELF manifest
work:

- **Byte units.** `offset` and `length` count bytes.
- **Identity.** `id` is stable within a manifest.
- **Categories and tags.** `kind` is the category. `tag` is optional bounded metadata.
- **Tree structure.** `parent` and `order` give the tree structure.

| Field | Content |
| --- | --- |
| `input` | `name`, `format` (`json`, `jsonc`, `jsonl`), `length`, `sha256` |
| `tokens` | The primary partition, in source order. Each row has `id`, absolute `offset`, positive `length`, and a `kind`: a `JsonWire.TokenKind` constructor name, or `lineEnd`. An optional `hex` field holds the token's inline bytes. |
| `nodes` | CST rows: `id`, `kind`, `parent`, `order`, `first_token`, `token_count`, absolute `offset` and `length`, `rel_offset` (the offset minus the parent's offset), `content_key`, and an optional `tag` of at most 256 bytes as JSON |
| `views` | Optional secondary spans. They may overlap and need only fit in the input. |
| `metadata` | Optional opaque JSON of at most 4 KiB |

Tokens can sit at any byte position; there is no grid. Trivia are explicit tokens:

- **Whitespace.** A maximal run of `20 09 0D 0A` is one token.
- **Comments.** Only the `jsonc` format has them. RFC 8259 has no comments, and a manifest
  for `json` input that contains a comment fails the reader check. A line comment ends
  before its line feed, matching the reader.
- **JSON Lines delimiters.** Each line's delimiter is a `lineEnd` token of LF or CRLF. The
  last line may have no terminator. A CR that is not followed by LF is whitespace.

  This is a different policy from `JsonLines.Records`, which keeps a CR in the record as
  trailing whitespace. A line node holds its content and its delimiter. A `record` node holds
  the content only. Per-line tokens carry absolute offsets, and `rel_offset` gives each one's
  position within its line.

`content_key` is a SHA-256 over the node's kind, its relative token layout and its bytes. It
is a cache key for finding reusable definitions. It is not evidence that two subtrees are
equal.

## Five separate checks

| Check | Untrusted (Python `check`) | Lean |
| --- | --- | --- |
| Coverage | Rows are ordered, gap-free and positive-width over `[0, length)` | `JsonWire.partitions` |
| Reassembly | Inline `hex` agrees with the input slice | `serialize? source rows = some source`. This holds for whatever `source` the rows are paired with, so it does not fix the bytes. |
| Byte identity | `length` and `sha256` agree with the input. This is a pre-filter only. | An exact comparison with literal bytes: `cstRope_toList` for the per-token leaves, `image_toList` for a page image, then `File.toList_readRange` for any read. No digest is evidence in Lean. |
| Shape | A single root, existing parents, no cycles, orders `0..k-1`, child token ranges inside the parent and in order, spans consistent with tokens, `rel_offset` | Relative content placed with `Span.Relative.reconstruct`. Two `KBytes` ropes over the same leaves. |
| Grammar | Not checked | `parseCst?` returns exactly the manifest's rows. `parse?_isSome_iff` turns acceptance into membership in `JsonBytes.language .rfc8259`. |

The Python lexer and parser only decide what to emit, and they reject malformed input with a
byte offset. They are outside the trust boundary; the tests compare them with Python's `json`
module as a sanity check only.

Lean checks the manifest against the reader. The examples show that the checks are
independent:

- **Relabelled kind.** A manifest that relabels one token's kind passes coverage and
  reassembly, but fails the reader check.
- **Same-width digit edit.** Changing the number `0` at byte 64 of `tiny.json` to `1`
  (`digitEdit`) keeps every row, so coverage, reassembly and the reader check all accept it.
  Only the exact leaf comparison rejects it: `cstRope.toList ≠ digitEdit.toList`, and the
  edited leaf breaks `sameBytes`. Changing the comma at byte 27 to a space also keeps every
  width, and the reader rejects that one.
- **Merged rows.** A manifest that merges two rows is still a partition, but it is not the
  reader's.
- **Rejected inputs.** The reader rejects a trailing comma, a raw LF inside a string and a
  truncated UTF-8 sequence.

## What the Lean examples check

Every check is `decide +kernel`. The theorems use only `propext`, `Classical.choice` and
`Quot.sound`. `native_decide` is not used.

- **Fixtures.** `tiny.json` (122 bytes) has CRLF and tab whitespace, the escapes `é`
  and `\"`, and the raw multibyte strings `😀猫` and `é`. For it and `tiny.jsonc`, Lean
  checks coverage, reassembly, and agreement with the reader's rows.
- **Membership theorem.** `tinyJson_mem` states membership in the RFC 8259 language.
- **JSON Lines.** `tiny.jsonl` has CRLF, LF and CRLF delimiters, padded records, and a last
  line without a terminator. Lean checks the physical partition with `none` as the
  delimiter. For each line it checks that the delimiter is LF or CRLF, that the content has
  no LF, and that the reader's rows, shifted to the line, match.
- **JSON Lines rejections.** A lone CR and an empty line are both rejected.
- **Local edit.** `tiny-edit.json` shortens the first string. The generator selects the
  largest node whose content key reappears at a new offset: the `nested` member. Its content
  is one definition, `subtree`, with relative spans. That same definition is placed in both
  documents by different placement facts (`before`, `after`). Lean checks both placements
  against each document's reader rows, and checks that the two byte windows are equal.
- **Ropes.** `tiny.json` has one `KBytes` leaf per token. `cstRope` groups the leaves by CST
  node, and `balancedRope` is a left-balanced index over the same leaf definitions. Lean
  proves that both hold the input's bytes, using `sameBytes`. The reader accepts the rope's
  bytes with the same rows, and a string token is read through the balanced index at its
  absolute offset.
- **Page image.** The image holds 1,202 bytes of generated JSON Lines in 512-byte sectors.
  Lean checks:
  - the image's bytes against the source;
  - coverage of the whole file;
  - a sidecar cut fact for the token straddling byte 512, a 70-byte string with escapes and
    multibyte characters. The token reads the same from the image, from the source, and as
    the two page-local reads around the cut, and the reader accepts it on its own;
  - every line, read from the image, parsed by the reader into exactly the manifest's rows.

  Moving the cut by one byte fails.

  `edited` changes byte 510 from `a` to `b`. That byte is inside the straddling token
  `[503, 573)` and on page 0, before the cut. Every line of the edited image still parses
  into the manifest's rows. The exact checks reject it: `edited.toList ≠ source.toList`, and
  the straddler's read differs from the source slice.

Build time on this machine is about 17 s for the Formats module and 48 s for the HDD module.

## Larger sample and packing (scratch)

These figures come from a sample that `sample_jsonl(11, 262144)` generates. The sample is not
committed.

| Measure | Value |
| --- | --- |
| Input | 262,354 bytes: 1,578 lines, 813 CRLF and 764 LF delimiters |
| Manifest | 41,831 tokens and 20,515 CST rows |
| Time | Generation 0.19 s, untrusted checks 0.07 s |
| Manifest size | 6.5 MB as compact JSON, about 25 times the input. Content keys and repeated field names dominate. |
| SQLite prototype | A scratch `tokens` and `cst_nodes` table pair of 2.4 MB, with the same rows and the same checks after a round trip. The SQLite demo is owned by the ELF work; these rows are not proof authority. |
| 512-byte pages | 513 pages, 433 straddling tokens. The sidecar cut facts take 18 KB, or about 7.6 KB more if written inline on the token rows. |
| 4 KiB pages | 65 pages, 55 straddlers. The sidecar takes 2.3 KB, inline about 0.9 KB. |

The packing table varies the byte budget of the variable-length `KBytes` leaves. Leaves are
cut only at token boundaries, and a token longer than the budget becomes a leaf of its own.

The Lean token count is a proxy, `lean_token_proxy`. It counts each numeral, dotted
identifier, `:=` and punctuation character once, and ignores whitespace and comments.

| Budget (bytes) | Leaves | Lean token proxy | Hex literal digits | Lean source bytes |
| ---: | ---: | ---: | ---: | ---: |
| 1, one leaf per token | 41,831 | 209,162 | 522,729 | 1,110,794 |
| 64 | 3,043 | 15,222 | 524,702 | 571,214 |
| 512 | 569 | 2,852 | 524,703 | 533,838 |
| 4,096 | 65 | 332 | 524,708 | 525,844 |
| 65,536 | 5 | 32 | 524,708 | 524,827 |

A packed `Nat` literal is a single Lean token however long it is, so the token count alone
says little about cost. The literal digits stay at about two per byte at every budget. Below
about 64 bytes, the per-leaf syntax roughly doubles the source size. The `pack` command fails
when its output would exceed `--max-lean-bytes` (1 MiB by default), so oversized files are
caught.

## Integration

Draft [#7452](https://github.com/hiloopai/silmaril-lean/pull/7452) proposes the generic
types. Once it lands, these examples move onto it without changing the manifest:

| This pilot | #7452 |
| --- | --- |
| Token rows | `partitionCheck 0 len` over `Span.Absolute`. `JsonWire.partitions` is the format-local equivalent used here. |
| CST rows and per-token leaves | `TBytes` branches and leaves, with `kind` and `tag` as the tag type |
| `before` and `after` placements | `Placed` and `placedCheck`. Relative content stays one definition. |
| The image check `image_toList` | `File.Denotes` and `denotesCheck` |
| `cstRope` and `balancedRope` | `bytes_eq_of_leaves` and `read_canon` |
| Grammar | `Recognizer.ofParse` over `parse?`, using `parse?_isSome_iff` |

Until #7452 lands, nothing here imports it.

## Limits

- **Python checks.** They are a fast pre-filter and diagnostic. They decide no grammar
  question.
- **Kernel cost.** The Lean examples are tiny and bounded. A scratch run of the same HDD
  example at 16 KiB with 4 KiB pages did not compile with default settings. The 16 KiB
  string literal hit `maxRecDepth`, and the `decide +kernel` checks hit the kernel's
  deterministic timeout after about 4.8 minutes. The `parseCst?` kernel check works on
  `List Char`, so larger inputs need `KBytes` literals instead of string literals, plus
  per-line or per-page checks, or a compiled checker under a trust policy.
- **Clang.** The Clang large-JSON work reads runtime `Bytes` and has no committed fixture.
  This pilot generates its own samples instead.
- **No adversarial fuzzing.** Malformed inputs and corrupted manifests are covered by fixed
  cases.
