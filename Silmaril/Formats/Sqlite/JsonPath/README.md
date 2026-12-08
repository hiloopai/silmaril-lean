# SQLite JSON Path Syntax and Operation Semantics

Import `Silmaril.Formats.Sqlite.JsonPath.Thms` for the public API and laws.
- Core AST, typed `resolve` / `update` seam, and algebraic laws: [Definitions](Defs.lean) · [Theorems](Thms.lean)
- Strict declared grammar parser, renderer, and observed lazy lookup: [Parse Defs](Parse/Defs.lean) · [Parse Thms](Parse/Thms.lean)
- `Silmaril.Formats.JsonPathProfile` bridge and common-fragment theorems: [Profile Defs](Profile/Defs.lean) · [Profile Thms](Profile/Thms.lean)
- Kernel-checked differential examples: [Checks](Checks.lean)
- Differential oracle fixture suite (54 cases verified against pinned SQLite 3.54.1):
  `tests/formats/sqlite-jsonpath/fixtures.json` · `tests/formats/sqlite-jsonpath/verify_oracle.py`

## Source Oracle Pin

- **SQLite 3.54.1**, vendored in `corpus/sqlite/upstream/sqlite-amalgamation-3540100/`
  (`sqlite3.c` SHA-256 `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`,
  see `corpus/sqlite/upstream.sha256`).
- Fossil check-in `555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`,
  Git commit `57520227c95396ce39ba6ecaac8d475b78dd3964` (`src/json.c`:
  `jsonUnescapeOneChar`, `jsonLabelCompare`, `jsonCreateEditSubstructure`,
  `jsonLookupStep`, `jsonInsertIntoBlob`, `jsonArrayLengthFunc`,
  `jsonExtractFunc`, `jsonRemoveFunc`, `jsonReplaceFunc`, `jsonSetFunc`,
  `jsonTypeFunc`).
- SQLite 3.54.1 documentation `json1.html` §§3.3, 4.8–4.14.

## Repository Survey and Reuse

- **JSON carrier**: reuses `KeyedRawJson Key Scalar` (`RawSyn Key Scalar .val`)
  and `RawJson Scalar := KeyedRawJson String Scalar` from `Silmaril.Formats.Json.Raw`.
  This indexed syntax preserves member order and duplicate keys, matching SQLite's
  ordered-member representation without collapsing duplicates.
- **`Silmaril.Formats.Json.RawPath`**: provides checked single-value lookup that
  rejects duplicate matching keys with `.error (.duplicateKey _)`. SQLite instead
  uses first-match lookup on duplicate object keys; on `WellFormed` (duplicate-free)
  documents and ordinary key/index steps, both models agree.
- **`Silmaril.Formats.JsonPathProfile`**: provides an AST-level singular-read
  profile over `JsonWire.Ast N` relating a singular subset of RFC 9535 to SQLite
  reads (not a full RFC 9535 parser or evaluator). It rejects `[#]` and `[#-0]`
  at admission, rejects duplicate keys, and does not cover path parsing or
  mutations. A dedicated bridge module relates this full SQLite path model to
  `JsonPathProfile` on their common fragment.
- **`Silmaril.Formats.Sqlite` and `Silmaril.Machine.SQLite`**: remain untouched;
  binary JSONB encoding and SQL/storage-class interop belong to separate tasks.

## Typed Seam (`resolve` and `update`)

The core model is parametric over `KeyedRawJson Key Scalar` via an explicit
`encodeKey : String → Key` (so both `RawJson Scalar` with `id` and `JsonWire.Ast N`
with `JsonWire.stringUnits` are supported without conversion):

- `resolveBy` / `resolve`: single-path read lookup (first-match on objects,
  0-based `[i]`, end-relative `[#-N]`, `[#]` and `[#-0]` returning `none`).
- `updateBy` / `update`: unified mutation seam for SQLite's five edit modes:
  `insert` (`json_insert`), `replace` (`json_replace`), `set` (`json_set`),
  `remove` (`json_remove`), and `arrayInsert` (`json_array_insert`).
- Convenience operation wrappers: `jsonExtract`, `jsonExtractMany`, `jsonType?`,
  `jsonArrayLength?`, `jsonInsert`, `jsonReplace`, `jsonSet`, `jsonRemove`,
  `jsonArrayInsert`, and left-to-right sequential multi-path folds (`*Many`).

## Declared Syntax vs Observed SQLite 3.54.1 Quirks

1. **Duplicate object keys**: SQLite scans members left-to-right and selects the
   *first* matching key on reads, `json_set`, `json_replace`, `json_insert`
   (no-op if present), and `json_remove` (removes only the first occurrence).
2. **`[#-0]` and `[len]` on writes**: In `jsonLookupStep`, `[#-0]` computes
   `kk = arrayCount - 0 = arrayCount`, behaving identically to `[#]`. Likewise,
   an explicit `[N]` where `N == arrayCount` reaches the end of the array with
   `kk == 0` and appends on `json_insert`, `json_set`, and `json_array_insert`,
   whereas `N > arrayCount` is a no-op (`NOTFOUND`).
3. **Substructure creation on missing paths**: `json_insert`, `json_set`, and
   `json_array_insert` create intermediate `{}` for `.key` steps and `[]` for
   `[0]`, `[#]`, or `[#-0]` steps; an intermediate `[N]` with `N > 0` or `[#-N]`
   with `N > 0` fails with `NOTFOUND`, leaving the document unchanged.
4. **Lazy / interleaved parsing (observed quirk)**: `jsonLookupStep` parses the
   path step-by-step during traversal. In particular, `[` checks `JSONB_ARRAY`
   before parsing the bracket body (so `json_extract('{}', '$[bad]')` returns
   `NULL` rather than a path error), and any miss stops before parsing the
   remaining path tail (so `json_extract('{}', '$.a[bad]')` returns `NULL`).
   Strict grammar parsing and lazy interleaved lookup are modeled separately.
5. **Root path `$` on mutations**: `json_replace` and `json_set` replace the
   root; `json_insert` and `json_array_insert` are no-ops; `json_remove` yields
   `removedRoot` (SQL `NULL`).

## Material Gaps (Explicitly Out of Scope Here)

- Binary JSONB wire format encoding/decoding (`JSONB_*` tags and varint sizes).
- SQL value projection, SQLite subtypes (`JSON_SUBTYPE`), and `->` / `->>`
  abbreviated PostgreSQL-compatible paths.
- SQLite's C-string NUL truncation of path arguments and `JSON_MAX_DEPTH` (1000)
  recursion cap.
- `json_patch`, `json_each`, and `json_tree` table-valued functions.
