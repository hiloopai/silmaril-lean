# Lemon and the SQLite parser

The [Lemon source AST](../../Silmaril/Formats/Lemon/Defs.lean) and
[Lean reader](../../Silmaril/Formats/Lemon/Reader/Defs.lean) represent a grammar before
conditional preprocessing. The [SQLite projection](../../Silmaril/Formats/Sqlite/Grammar/Lemon/Defs.lean)
produces a named, ordered CFG with explicit precedence, fallback, and wildcard
metadata. Separate APIs construct a logical LALR automaton, normalize the
runtime decisions, and feed a bounded parser. The [runtime contract](lemon-runtime.md)
also applies to machines supplied directly by a caller.

## Pin and checks

The parser regression uses SQLite revision
`1e4e45df2465b56feeccc75f413be502768f95a9`. This pin is independent of the
[3.54.1 amalgamation used for the ELF corpus](../../corpus/sqlite/package.toml).
The checker downloads and verifies the exact public grammar, generator,
template, and source archive. SQLite's public-domain source notices are
retained in those files. The two native reprints are regenerated and
hash-checked with the input path `parse.y`. [Pins](../../tools/sqlite-lemon/pins.json) ·
[Upstream source](https://github.com/sqlite/sqlite/tree/1e4e45df2465b56feeccc75f413be502768f95a9) ·
[SQLite public-domain dedication](https://sqlite.org/copyright.html) ·
[Lemon manual](https://sqlite.org/src/doc/trunk/doc/lemon.html)

From the repository root on Linux, with the pinned Lean toolchain, a C
compiler, binutils, Make, Python 3, and the standard shell and download tools,
run:

```sh
make sqlite-lemon-check
```

This builds the Lean checks and proof headers with warnings as errors and runs
the native comparisons. SQLite's build uses its bundled Jim Tcl. For source
and table comparisons without building the SQLite amalgamations, run
`lake build --wfail sqlite-lemon-tables` and then
`bash tools/sqlite-lemon/check.sh`. The two Lean executables can also run their
fixtures directly with no arguments. The repository's `make check` runs the
full comparison when `sqlite-lemon-tables` is in scope.

## Source and grammar

The reader retains both guard arms. It keeps rule order and occurrences,
aliases, epsilon rules, compound slot spelling, explicit precedence overrides,
and C bodies, including the special `{NEVER-REDUCE}` marker. Braced arguments
preserve their interior verbatim with nested braces, C comments, and quotes.
Ordinary comments and whitespace are trivia. A guard may select complete
rules or directives, or members of a supported token-list declaration.
`%if` supports macro names, `!`, parentheses, `&&`, and `||`, with the
pinned generator's short circuit at the first unparenthesized operator.
A compound's separator must touch the following terminal. The reader reports
unknown directives, control lines inside payloads, and guards that split
unsupported constructs. C payloads are opaque.

The projection expands each rule's compound slots as a left-to-right
Cartesian product. It resolves token classes at the point of use and
chooses the explicit start or first active LHS. The source check compares
all configured AST items against a Lean read of Lemon's `-E` output. It
independently expands the native `-g` reprint and uses the native numbering
map to compare the ordered productions and their explicit overrides with
multiplicity. It also compares start, symbol inventories, fallback, wildcard,
and precedence with the C probe. The inventory includes `part_opt`, which
SQLite declares without a production. A changed-RHS fixture holds counts fixed
and must change the ordered rows. The source fixture covers both branches,
nested preprocessor guards, conditions in directives, action bodies and
malformed input. [Source check](../../tests/formats/sqlite-lemon/Lemon.lean)

| Profile | Defined macros | Active AST items | Rule occurrences | Expanded rows |
| --- | --- | ---: | ---: | ---: |
| Default | None | 600 | 412 | 463 |
| Extended | `SQLITE_ENABLE_UPDATE_DELETE_LIMIT`, `SQLITE_ENABLE_ORDERED_SET_AGGREGATES` | 603 | 414 | 469 |

The [lookup fixture](../../tests/formats/sqlite-lemon/fixtures/lemon-lookup.y)
checks two explicit broad CFG derivations. On `BEGIN Y`, the broad matcher
can take the fallback `ID` class arm, while native lookup takes the direct
`BEGIN` entry and expects `X`. On `OTHER Z`, the broad matcher can take
`ANY`, while native lookup finds the fallback `ID` entry first and
expects `Y`. The native controls accept `BEGIN X`, `OTHER Y` and
`UNKNOWN Z`. The public check uses these two derivations, so it requires
no general chart parser. A general source-correctness proof, comparison
with SQLite's syntax diagrams, and keyword extraction are outside this check.

## Logical and packed tables

[Elaboration](../../Silmaril/Formats/Lemon/Table/Source/Defs.lean) numbers
rule occurrences across both guard arms and preserves each compound as one
slot. [Construction](../../Silmaril/Formats/Lemon/Table/Construction/Defs.lean)
saturates nullable and FIRST facts, builds reachable LR(0) kernels, and
propagates lookaheads through closure and shift edges. The same kernel
unions incoming lookaheads. Conflict resolution uses the explicit rule
precedence or the first precedence-bearing symbol in its ordered RHS.
Unresolved shift/reduce comparisons keep the shift. Tied reduce/reduce
comparisons keep the earlier occurrence. In the pinned nonassoc branch a
shift becomes an explicit error and a reduction can survive the same cell.
[Lookup laws](../../Silmaril/Formats/Lemon/Table/Thms.lean) ·
[Pinned generator](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/tool/lemon.c)

The logical probe runs just after `FindActions`. It compares every kernel,
closure item, lookahead, whole-slot transition, logical action, conflict
count, and rule shape by symbol name and source rule identity. The packed
probe additionally checks that the identity instrumentation leaves the
generated parser byte-for-byte equal to the output of plain Lemon.
[Native export](../../tools/sqlite-lemon/logical-export.inc) ·
[Lean table check](../../tests/formats/sqlite-lemon/LemonTable.lean)

The [normalizer](../../Silmaril/Formats/Lemon/Table/Runtime/Normalize/Defs.lean)
takes native symbol and pre-compression state numbering, chooses default
reductions, creates shift-reduces, follows eligible unary gotos, sorts
states, and elides trailing auto-reduce states. The [packed lookup](../../Silmaril/Formats/Lemon/Table/Runtime/Defs.lean)
checks the row offset, bounds, and the matching tag. Effective terminal
lookup tries a direct hit, one fallback, a non-EOF wildcard, and the row
default in that order. An explicit error is a direct hit. A pending
reduction bypasses lookup. [Packed lookup laws](../../Silmaril/Formats/Lemon/Table/Runtime/Thms.lean)

The compiled [packed probe](../../tools/sqlite-lemon/packed-export.inc) uses
the emitted arrays and native lookup functions. It compares every retained
state's row default, all direct terminal and nonterminal cells, effective
terminal decisions including EOF, and the decoded gotos at present
nonterminal cells. It checks rule numbers, arities, action ranges and
pending-reduction pass-through. Lemon chooses the packed offsets.

| Grammar | Logical states | Conflicts | Logical rows | Retained / elided | Terminal decisions | Goto hits / cells |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| SQLite default | 867 | 0 | 272,332 | 600 / 267 | 112,200 | 936 / 81,000 |
| SQLite extended | 879 | 0 | 284,441 | 611 / 268 | 114,868 | 949 / 82,485 |
| Precedence | 38 | 0 | 660 | 34 / 4 | 918 | 14 / 238 |
| LALR merge | 22 | 3 | 214 | 21 / 1 | 252 | 9 / 84 |
| Lookup | 8 | 0 | 69 | 5 / 3 | 50 | 2 / 10 |
| Push | 21 | 0 | 184 | 11 / 10 | 187 | 8 / 77 |

The precedence fixture has one explicit packed terminal error. The profile
excludes overlapping shifts from distinct slots, mutation of a named token
class by a compound suffix, chained fallbacks and the special `error`
production. The probes give finite evidence for the profiles and fixtures.
General correctness of construction, normalization, and packed-C
correspondence remains open.

## Bounded push and transaction syntax

The [adapter](../../Silmaril/Formats/Lemon/Table/Runtime/Push/Defs.lean)
connects normalized decisions to the fixed-capacity engine. The caller's
hooks receive the stable reduction identity, top-first RHS entries, original
lookahead and payload (including EOF), immutable bindings, and current
world. A terminal shift-reduce stores the original major and minor and
returns with pending control. A reduction checks its arity and follows the
goto of the exposed state. A compressed goto can schedule another
reduction on the same push. The [adapter laws](../../Silmaril/Formats/Lemon/Table/Runtime/Push/Thms.lean)
cover these pending decisions and the shift-reduce feed. The
[bounded-run theorem](../../Silmaril/Formats/Lemon/Runtime/Execution/Thms.lean)
relates a completed report to the abstract stack, world, and event trace
under the capacity precondition. Fuel exhaustion returns the committed
prefix with the current push unfinished.

The check builds both pinned SQLite amalgamations and compares their
generated parser to the packed probe after removing path headers and line
directives. It adds trace hooks at counted anchors and replays the outer
driver's actual input. Each observed push stays on the 50-entry inline
stack. It compares reduction identity and original lookahead, shifts,
callback and discard order, and each final control/major stack. Minors are
observed through fixture effects. Nested SQLite parses continue normally.
[Native driver tests](../../tests/formats/sqlite-lemon/LemonPushNative.c) ·
[Trace instrumentation](../../tools/sqlite-lemon/trace-lemon-push.awk) ·
[Replay](../../tests/formats/sqlite-lemon/LemonPush.lean)

| Profile | Streams | Pushes | Reductions (max per push) | Pending gotos | Accept / syntax error / overflow |
| --- | ---: | ---: | ---: | ---: | ---: |
| SQLite default | 12 | 46 | 52 (6) | 18 | 1 / 5 / 0 |
| SQLite extended | 12 | 56 | 68 (14) | 22 | 1 / 3 / 0 |
| Fixed-depth fixture | 6 | 25 | 11 (2) | 1 | 4 / 2 / 2 |

The driver assertions distinguish successful commands, syntax errors, and
SQLite execution errors. The default profile rejects the extension examples
at the parser. The extended profile shifts their semicolon and SQLite reports
an execution error. Some transaction commands stop at the semicolon in the
driver. An explicit EOF on their Lean prefixes reaches parser acceptance.

## Transaction token correspondence

The [independent recognizer](../../Silmaril/Formats/Sqlite/Sql/Transactions/Lemon/Language/Defs.lean)
accepts lists over BEGIN, DEFERRED, IMMEDIATE, EXCLUSIVE, TRANSACTION,
COMMIT, END, ROLLBACK, ID, STRING and SEMI. A list must contain one or more
semicolon-terminated commands. A bare semicolon is an empty command. BEGIN
allows an optional mode, with DEFERRED as the default. BEGIN, COMMIT/END and
ROLLBACK allow an optional TRANSACTION suffix with an optional name. In the
name position the alphabet supplies ID, STRING and the six keywords that
fall back to ID. Each unnamed transaction contributes one
[transaction AST](../../Silmaril/Formats/Sqlite/Sql/Transactions/Lemon/Defs.lean).
Named transactions and empty commands contribute no AST.

The [correspondence](../../Silmaril/Formats/Sqlite/Sql/Transactions/Lemon/Pinned/Thms.lean)
proves two-way acceptance with the exact AST list in source order. It starts
with an empty stack, stops on the first failed push, and supplies one explicit
EOF after all token shifts. It covers arbitrary list lengths at a fixed capacity
of 50 entries, including the sentinel, and at least eight decisions of fuel per
push. Under these conditions every list produces acceptance or syntax rejection.
Smaller fuel budgets may exhaust and leave a push unfinished. Savepoints,
ROLLBACK TO, EXPLAIN, tokens outside the listed alphabet, tokenizer behavior,
and SQLite execution are outside this contract.

The finite proof checks 190 concrete stack and syntax-phase pairs with every
token and EOF using a list-backed view of the normalized table. Both the view
and the full table use the same terminal lookup, push adapter and bounded
interpreter. The normal regression reconstructs both full tables from the
SHA-256-checked pin, compares the direct footprint cells and production
metadata, and compares all 2,280 bounded one-push reports for each profile.
The kernel checks the correspondence on the view and the theorem that lifts it
to any full table passing the finite report comparison. The source downloads,
reader and full-table reconstruction run in the regression. Generated C
control, growable stacks, semantic C actions and the SQLite driver have
separate validation boundaries.
