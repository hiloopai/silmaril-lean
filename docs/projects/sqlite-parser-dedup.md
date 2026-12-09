# SQLite parser and AST dedup inventory

This note records the current parser surfaces and the first migration slice for
separating concrete SQL recognition from the shared semantic representation. It
is intentionally additive: it does not change the accepted SQLite grammar,
session merge/closure queues, file-vs-memory behavior, or relational
`Answer`/`SqlTruth` bridges.

## Existing parser surfaces

- `Silmaril/Machine/SQLite/Tokenizer/Defs.lean` and
  `Silmaril/Machine/SQLite/Parser/Defs.lean` own the verified point-read grammar
  `SELECT column FROM table WHERE rowid = ?1` plus an optional semicolon. The
  tokenizer normalizes ASCII words to lowercase and admits only the token
  alphabet needed by that profile. It tracks no byte offsets; diagnostics are
  the coarse `lexical`/`outsideGrammar` errors exposed by
  `Silmaril/Machine/SQLite/CommandProcessor/Defs.lean`.
- `Silmaril/Semantics/SQLite/Relational/Statement/Defs.lean` and
  `Silmaril/Semantics/SQLite/Relational/Fragment/Defs.lean` own the shared
  semantic representation: `Statement Ref`, `Invocation Ref`, `CheckedRequest`,
  and explicit `unsupported` replies. Catalog specialization lives in
  `Silmaril/Semantics/SQLite/Relational/Executor/Catalog/Defs.lean`, where
  `Names` carries the `(table, column)` payload and the catalog decides whether
  a parsed point read is invocable or unsupported.
- `Silmaril/Formats/Sqlite/Shell/Defs.lean` has a fixed-table read-only parser
  for the sample shell profile. It recognizes selected `SELECT` forms over
  `sample(id, amount)`, including `WHERE id = <int>`, `ORDER BY id`, and
  `LIMIT`/`OFFSET`. It is intentionally string-splitting and profile-specific,
  not a general SQL parser.
- `tools/sqlite-lean/SqliteCreate/Session/Input.lean` is the in-memory session
  parser. It frames scripts while preserving quoted semicolons and comments,
  then parses a DDL/DML subset into the executable session AST in
  `tools/sqlite-lean/SqliteCreate/Session/Database.lean`. It uses Lean's Parsec
  and deliberately preserves distinctions that matter to the shell profile:
  file sessions are rejected separately from `:memory:`, trigger bodies stop the
  batch, keyword and identifier quoting rules stay local, and errors remain
  statement-level strings without exact offsets.
- `Silmaril/Formats/Sqlite/Grammar/Lemon/*` and
  `Silmaril/Machine/SQLite/Parser/Lemon/*` contain the SQLite Lemon grammar and
  validation machinery. They are not yet the parser used by either shell
  surface.

## First dedup slice

`Silmaril/Machine/SQLite/Parser/Relational/Defs.lean` now adapts the concrete
point-read parser result to the existing relational AST:

- `Parser.Statement.toRelational` embeds a parsed point read into
  `Silmaril.SQLite.Relational.Statement CatalogExecutor.Names`.
- `Parser.Statement.ofRelational` projects the shared representation back to
  the concrete parser statement only when the table and column names satisfy the
  parser's existing normalized-name profile.
- `Parser.Statement.invocation` attaches the optional host-parameter binding
  using the shared `Invocation` type.
- `CommandProcessor.invocation` delegates to this adapter instead of rebuilding
  the relational statement inline.

The proved round-trip in
`Silmaril/Machine/SQLite/Parser/Relational/Thms.lean` is intentionally narrow:
well-formed parser statements round-trip through the shared relational
statement, and any successfully parsed token stream has such a round-trip. This
reuses the semantic AST without broadening SQL syntax or changing catalog
classification (`invoke` vs `unsupported`).

## Keyword recognizer migration candidate

Draft PR #10255 adds the reusable keyword API. The first practical SQL-parser
consumer should be `tools/sqlite-lean/SqliteCreate/Session/Input.lean`: its
private `keywords : List String` duplicates the new
`Silmaril.Formats.Sqlite.Sql.Keywords.sqlite` support exactly. Replacing the
local list with `Silmaril.Formats.Sqlite.Sql.Keywords.recognizesString` keeps
the parser-local `word` scanner responsible for token boundaries, remains
exact-token only (`selectx` is not a keyword; `is` is still accepted as an exact
keyword even though it prefixes `isnull`), and keeps ASCII case-insensitive
matching without adopting any broader parser behavior.

## Migration gates

- Keep the session parser and runtime queue stable until PR #10246 lands; that
  PR moves file-session framing and snapshot behavior. Any migration of
  `SqliteCreate.Session.Input` should rebase on it and preserve file/memory
  admission, transaction framing, trigger-stop behavior, and existing regression
  outputs.
- Keyword ownership is external to this slice. The planned interface is a
  standalone `Silmaril.Data.Keyword` layer over `Silmaril.Data.BytesTrie`, with
  explicit ASCII-fold policy, exact `String`/`List UInt8`/`ByteArray`
  membership, prefix classification, a declaration macro, and sorted normalized
  support. Future SQL-parser migration should consume that published interface
  once available; until then, keep existing parser-local keyword behavior and do
  not add a competing keyword declaration or depend on unpublished code.
- Do not change relational `Answer`/`SqlTruth` bridge modules from the #10189
  line for this parser dedup effort.
- Before replacing a concrete parser with a shared parser surface, add an
  explicit adapter law at the boundary and pin behavior with the existing
  sqlite-shell/session regressions.
