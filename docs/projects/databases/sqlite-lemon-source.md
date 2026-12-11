# Pinned SQLite Lemon source certificate

[Public theorems](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Pinned/Thms.lean) ·
[Upstream parse.y](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/src/parse.y) ·
[Artifact hashes](../../../tools/sqlite-lemon/pins.json)

`Pinned.default_source` and `Pinned.extended_source` identify the entire
`Table.Grammar` returned by reading and elaborating the pinned source chunks.
The two profiles use no feature macros, or both
`SQLITE_ENABLE_UPDATE_DELETE_LIMIT` and `SQLITE_ENABLE_ORDERED_SET_AGGREGATES`,
respectively. The named grammars include the start symbol, the complete
ordered production array with stable source occurrence IDs, resolved compound
slots, effective precedence tokens and explicit C-action flags. They also
include the terminal alphabet, precedence declarations, fallback mappings,
and wildcard.

## Kernel checks

The proof replays `Source.read` on each consecutive chunk and checks the
proposed AST for that chunk by definitional equality. The elaborator supplies
those intermediate AST literals, and Lean checks every one. The proof
then joins the ordered ASTs. It checks the elaboration state at each
chunk boundary, threads the source occurrence counter across the cuts, and
checks rule finalization and metadata against the independent grammar literals.
The guards and elaboration run in Lean. The C probe and its compiler supply
data used in the statement. Lean's kernel checks the equalities.

The statement uses `Source.readChunks`, where each cut lies between complete
top-level items. The native regression also compares the full guarded AST
from the chunked read against the whole-file read. The certificate's output
is grammar data for building tables. C bodies are opaque to the reader,
and the theorem leaves parser table construction and runtime behavior to
separate developments.

## Provenance checked by CI

The existing SQLite Lemon check downloads the public, SHA-256-verified
`parse.y`, Lemon generator and parser template at the pinned revision.
It regenerates the Lean input literals from the ASCII source with every
byte preserved, including trivia, line endings and the final newline.
The chunks are the sole copy of the source in this certificate, and
`Pinned.sourceText` concatenates them in file order.

The grammar literals are regenerated from an instrumented build of pinned
Lemon. The source probe runs after native reading and precedence inference.
It reads both actual profiles, records each rule's terminating-dot byte
offset, and resolves stable occurrence IDs against a third native read with
both guard arms visible. That third read blanks control text byte for byte
and supplies the occurrence order only. The probe preserves declaration
order for precedence and fallback and active source order for production
rows. CI compares both regenerated Lean modules byte for byte with the
committed files. The full suite continues to check native `-E` and `-g`
output and the generated parser.

To build the proof and run the source provenance check from the repository
root, use the pinned Lean toolchain, a C compiler, Python 3 and the usual
shell and download tools.

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Thms
bash tools/sqlite-lemon/check.sh --source-only
```

`make sqlite-lemon-check` runs the proof build and full native suite.
