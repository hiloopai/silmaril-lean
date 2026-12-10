# Lemon and the SQLite parser

This development models Lemon grammars, LALR table construction, packed runtime
tables, and a fixed-depth push parser in Lean 4, with differential checks
against pinned upstream Lemon and SQLite.

## Reading path

| Layer | Lean modules | Guide |
| --- | --- | --- |
| Source AST, reader, and broad CFG projection | [`Lemon/Defs.lean`](../../../Silmaril/Formats/Lemon/Defs.lean), [`Lemon/Reader/Defs.lean`](../../../Silmaril/Formats/Lemon/Reader/Defs.lean), [`Sqlite/Grammar/Lemon/Defs.lean`](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Defs.lean) | [Source and broad CFG](#source-and-broad-cfg) |
| Logical LALR automaton and lookup laws | [`Table/Defs.lean`](../../../Silmaril/Formats/Lemon/Table/Defs.lean), [`Table/Source/Defs.lean`](../../../Silmaril/Formats/Lemon/Table/Source/Defs.lean), [`Table/Construction/Defs.lean`](../../../Silmaril/Formats/Lemon/Table/Construction/Defs.lean), [`Table/Thms.lean`](../../../Silmaril/Formats/Lemon/Table/Thms.lean) | [Logical and packed tables](#logical-and-packed-tables) |
| Checked LR(0) construction | [Pinned construction theorems](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Pinned/Construction/Thms.lean) | [LR(0) witness and regeneration](sqlite-lemon-construction.md) |
| Exact nullable and FIRST | [Pinned FIRST theorems](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Pinned/First/Thms.lean) | [Rank witnesses and regeneration](sqlite-lemon-first.md) |
| Exact propagated lookaheads | [Pinned lookahead theorems](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Pinned/Lookahead/Thms.lean) | [Source links and rank replay](sqlite-lemon-lookahead.md) |
| Exact ordered logical actions | [Pinned action theorems](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Pinned/Actions/Thms.lean) | [Candidate coverage and precedence](sqlite-lemon-actions.md) |
| Normalized runtime tables and packed lookup | [`Table/Runtime/Defs.lean`](../../../Silmaril/Formats/Lemon/Table/Runtime/Defs.lean), [`Table/Runtime/Normalize/Defs.lean`](../../../Silmaril/Formats/Lemon/Table/Runtime/Normalize/Defs.lean), [`Table/Runtime/Thms.lean`](../../../Silmaril/Formats/Lemon/Table/Runtime/Thms.lean) | [Logical and packed tables](#logical-and-packed-tables) |
| Bounded push adapter, interpreter, and transaction algebra | [`Table/Runtime/Push/Defs.lean`](../../../Silmaril/Formats/Lemon/Table/Runtime/Push/Defs.lean), [`Table/Runtime/Push/Thms.lean`](../../../Silmaril/Formats/Lemon/Table/Runtime/Push/Thms.lean), [`Runtime/Execution/Defs.lean`](../../../Silmaril/Formats/Lemon/Runtime/Execution/Defs.lean), [`Runtime/Execution/Thms.lean`](../../../Silmaril/Formats/Lemon/Runtime/Execution/Thms.lean), [`Transactions/Lemon/Defs.lean`](../../../Silmaril/Formats/Sqlite/Sql/Transactions/Lemon/Defs.lean) | [Bounded push and transaction syntax](#bounded-push-and-transaction-syntax) |
| Grammar derivations and interpreter correspondence | [`Semantics/Defs.lean`](../../../Silmaril/Formats/Lemon/Semantics/Defs.lean), [`Semantics/Execution/Thms.lean`](../../../Silmaril/Formats/Lemon/Semantics/Execution/Thms.lean) | [Certified grammar derivations](#certified-grammar-derivations) |
| Parser-object memory contract, native layout/ABI, and ELF transfer | [`Runtime/Defs.lean`](../../../Silmaril/Formats/Lemon/Runtime/Defs.lean), [`Runtime/Memory/Defs.lean`](../../../Silmaril/Formats/Lemon/Runtime/Memory/Defs.lean), [`Runtime/Memory/Thms.lean`](../../../Silmaril/Formats/Lemon/Runtime/Memory/Thms.lean), [`Runtime/Tests.lean`](../../../Silmaril/Formats/Lemon/Runtime/Tests.lean) | [Lemon parser objects and linked ELF](lemon-runtime.md) |

## Quick start and checks

From the repository root on Linux—with the pinned Lean toolchain, a C compiler,
binutils (`nm`), GNU Make, Python 3, and standard shell/download tools (`bash`,
`awk`, `sed`, `cmp`, `tar`, `curl`, `sha256sum`)—run the full build, theorem
check, and native differential suite:

```sh
make sqlite-lemon-check
```

This builds `SQLITE_LEMON_TARGETS` (`sqlite-lemon-tables`,
`sqlite-lemon-source` via its Lake dependency, all Lemon theorem headers, and
`Silmaril.Formats.Lemon.Runtime.Tests`) with `--wfail`, then runs
`bash tools/sqlite-lemon/check.sh --push`. SQLite's build uses its bundled Jim
Tcl. The repository's `make check` runs the same `--push` comparison whenever
`sqlite-lemon-tables` is in scope.

Two narrower entry points are available for faster iteration:

- **Source and table differentials without building SQLite amalgamations:**
  ```sh
  lake build --wfail sqlite-lemon-tables
  bash tools/sqlite-lemon/check.sh
  ```
- **Offline fixture-only runs (no network download):**
  ```sh
  lake build --wfail sqlite-lemon-tables
  .lake/build/bin/sqlite-lemon-source
  .lake/build/bin/sqlite-lemon-tables
  ```

## Pinned sources and attribution

The differential checks pin SQLite revision
`1e4e45df2465b56feeccc75f413be502768f95a9`. This pin is independent of the
[3.54.1 amalgamation used for the ELF corpus](../../../corpus/sqlite/package.toml).
`tools/sqlite-lemon/check.sh` downloads and SHA-256 checks `tool/lemon.c`,
`tool/lempar.c`, and `src/parse.y` (plus the source archive `sqlite.tar.gz`
under `--push`) in a temporary directory. Upstream public-domain notices are
retained in the downloaded files, and separately licensed files in the source
archive retain their own notices. The two native `-g` reprints (`default.lemon`
and `extended.lemon`) are regenerated with input path `parse.y` and hash-checked
against the pin receipt.

[Pin receipt](../../../tools/sqlite-lemon/pins.json) ·
[Upstream notice](../../../tools/sqlite-lemon/NOTICE.md) ·
[Pinned upstream tree](https://github.com/sqlite/sqlite/tree/1e4e45df2465b56feeccc75f413be502768f95a9) ·
[SQLite public-domain dedication](https://sqlite.org/copyright.html) ·
[Lemon manual](https://sqlite.org/src/doc/trunk/doc/lemon.html)

## Proved theorems, validations, and open work

Keep three categories of evidence distinct:

1. **Kernel-checked Lean theorems** (standard axioms only):
   - [`Table/Thms.lean`](../../../Silmaril/Formats/Lemon/Table/Thms.lean):
     `effectiveLookup_direct`, `effectiveLookup_fallback`,
     `effectiveLookup_wildcard`, `effectiveLookup_eof_default`,
     `effectiveLookup_default` (exact priority order of effective terminal
     lookup).
   - [`Table/Runtime/Thms.lean`](../../../Silmaril/Formats/Lemon/Table/Runtime/Thms.lean):
     `Packed.slot_tag_miss`, `Packed.slot_tag_hit`, `Tables.terminal_pending`
     (tag-checked packed slot lookup and pending-reduction pass-through).
   - [`Table/Runtime/Push/Thms.lean`](../../../Silmaril/Formats/Lemon/Table/Runtime/Push/Thms.lean):
     `PushTable.terminal_shiftReduce`, `PushTable.pending_reduce`,
     `PushTable.goto_reduce`, `PushTable.feed_shiftReduce` (adapter laws for
     shift-reduce and pending gotos).
   - [`Runtime/Execution/Thms.lean`](../../../Silmaril/Formats/Lemon/Runtime/Execution/Thms.lean):
     `runFeed_sound` and `runPush_sound` (soundness of completed bounded
     interpreter runs against the abstract `Feed`/`Push` relations under the
     capacity precondition).
   - [`Runtime/Memory/Thms.lean`](../../../Silmaril/Formats/Lemon/Runtime/Memory/Thms.lean):
     six capacity, inline-slot, raw/live separation, and allocation/free storage
     theorems detailed in [Lemon parser objects and linked ELF](lemon-runtime.md#fixed-depth-runtime-contract).
   - [`Transactions/Lemon/Pinned/Thms.lean`](../../../Silmaril/Formats/Sqlite/Sql/Transactions/Lemon/Pinned/Thms.lean)
     proves two-way acceptance and exact AST projection for the
     [transaction token profile](#transaction-token-correspondence).

2. **Executable differential validations** (finite evidence for the pinned
   revision, two SQLite profiles, and four small fixtures):
   - Source AST, `-E`/`-g` reprint, and broad-CFG metadata checks
     ([`Lemon.lean`](../../../tests/formats/sqlite-lemon/Lemon.lean)).
   - Uncompressed logical LALR table and compiled packed-C lookup comparisons
     ([`LemonTable.lean`](../../../tests/formats/sqlite-lemon/LemonTable.lean),
     [`logical-export.inc`](../../../tools/sqlite-lemon/logical-export.inc),
     [`packed-export.inc`](../../../tools/sqlite-lemon/packed-export.inc)).
   - Instrumented push-trace replay against the pinned SQLite amalgamations and
     fixed-depth fixture ([`LemonPush.lean`](../../../tests/formats/sqlite-lemon/LemonPush.lean),
     [`LemonPushNative.c`](../../../tests/formats/sqlite-lemon/LemonPushNative.c),
     [`trace-lemon-push.awk`](../../../tools/sqlite-lemon/trace-lemon-push.awk)).
   - Standalone parser C signatures, Linux x86-64 LP64 layout, and `nm` export
     checks ([`LemonAbi.c`](../../../tests/formats/sqlite-lemon/LemonAbi.c)),
     detailed in [Native layout and ABI evidence](lemon-runtime.md#native-layout-and-abi-evidence).

3. **Assumptions, profile exclusions, and remaining open work**:
   - **C semantic actions are opaque:** the reader preserves C action payloads
     verbatim without parsing or modeling their C semantics.
   - **Parser vs. SQL driver and execution:** the Lean model covers the Lemon
     parser state machine, not SQLite's tokenizer, semicolon insertion, stopping
     rule, schema resolution, or VDBE execution (`src/tokenize.c` and SQLite
     semantic actions remain outside the model).
   - **Fixed-depth stack only:** SQLite enables `YYDYNSTACK` via `%realloc` and
     `%free`, whereas the Lean runtime models a positive fixed `YYSTACKDEPTH`
     with `YYNOERRORRECOVERY` and no `error` symbol. All traced SQLite pushes in
     the regression stay within the 50-entry inline array; growable-stack
     refinement remains open (see
     [SQLite growable stack and driver boundary](lemon-runtime.md#sqlite-growable-stack-and-driver-boundary)).
   - **General generator/parser correctness:** general proofs of source-reader
     correctness, LALR construction, table normalization, and byte-to-machine
     refinement remain open. The [emitted-source control proof](sqlite-lemon-emitted-control.md)
     compares the two pinned packed tables with the normalized Lean snapshots.
   - **Linked ELF transfer:** connecting the runtime memory contract to a
     compiled `ET_REL` parser object and certified static/dynamic ELF links
     remains future work; see
     [Transferring an ET_REL contract to an executable](lemon-runtime.md#transferring-an-et_rel-contract-to-an-executable).

## Source and broad CFG

The [pinned source certificate](sqlite-lemon-source.md) checks the full
ordered active grammar and metadata for both configurations in Lean.

The [Lemon source AST](../../../Silmaril/Formats/Lemon/Defs.lean) and
[Lean reader](../../../Silmaril/Formats/Lemon/Reader/Defs.lean) represent a grammar
before conditional preprocessing. The reader retains both guard arms, rule order
and occurrences, aliases, epsilon rules, compound slot spelling, explicit
precedence overrides, and C bodies (including the `{NEVER-REDUCE}` marker).
Braced arguments preserve their interior verbatim across nested braces, C
comments, and quotes; ordinary comments and whitespace are trivia. Guards may
select complete rules or directives, or members of `%token`, `%token_class`,
`%fallback`, `%left`, `%right`, and `%nonassoc`. `%if` supports macro names,
`!`, parentheses, and right-associative `&&`/`||` (matching the pinned
generator's short circuit at the first unparenthesized operator). Compound
separators (`|` and `/`) must touch the following terminal. The reader rejects
NUL bytes, unknown directives, control lines not at column 0 or crossing
comments/payloads, and guards that split unsupported constructs.

The [SQLite broad CFG projection](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Defs.lean)
expands each rule's compound slots as a left-to-right Cartesian product,
resolves token classes at their point of use, and selects the explicit
`%start_symbol` or first active LHS. The
[source check](../../../tests/formats/sqlite-lemon/Lemon.lean) verifies:

- all configured AST items match a Lean read of Lemon's `-E` output, including
  SQLite's `NEVER-REDUCE` rule on `ecmd`;
- independently expanded rows from Lemon's `-g` reprint, reordered via the
  native rule-numbering map, match the projected productions and explicit
  precedence overrides with multiplicity;
- start symbol, terminal/nonterminal inventories (including `part_opt`, which
  SQLite declares without a production), fallback, wildcard, and precedence
  match the native C probe;
- a same-size changed-RHS mutation (`ecmd ::= SEMI.` to `ecmd ::= RP.`) holds
  rule and expanded-row counts fixed while changing the ordered rows;
- unit fixtures cover both guard arms, nested guards, conditions inside
  directives, action payloads, and eight malformed inputs.

| SQLite profile | Defined macros | Active AST items | Rule occurrences | Expanded rows |
| --- | --- | ---: | ---: | ---: |
| Default | None | 600 | 412 | 463 |
| Extended | `SQLITE_ENABLE_UPDATE_DELETE_LIMIT`, `SQLITE_ENABLE_ORDERED_SET_AGGREGATES` | 603 | 414 | 469 |

The [lookup fixture](../../../tests/formats/sqlite-lemon/fixtures/lemon-lookup.y)
illustrates why broad CFG expansion is coarser than Lemon's runtime lookup: on
`BEGIN Y`, the broad matcher can take the fallback `ID` arm while native lookup
takes the direct `BEGIN` entry and expects `X`; on `OTHER Z`, the broad matcher
can take wildcard `ANY` while native lookup takes fallback `ID` first and
expects `Y`. Running the compiled fixture confirms native Lemon accepts
`BEGIN X`, `OTHER Y`, and `UNKNOWN Z` and rejects `BEGIN Y` and `OTHER Z`. The
Lean check verifies those two broad-CFG derivations directly, without requiring
a general chart parser. Comparison with SQLite's syntax diagrams and keyword
extraction are outside this check.

## Logical and packed tables

The [emitted-source control proof](sqlite-lemon-emitted-control.md) checks the
two pinned packed C tables and lifts their agreement with the normalized Lean
snapshots to arbitrary streams in the abstract push runtime.

[Elaboration](../../../Silmaril/Formats/Lemon/Table/Source/Defs.lean) numbers rule
occurrences across both guard arms and preserves each compound slot unexpanded.
[Construction](../../../Silmaril/Formats/Lemon/Table/Construction/Defs.lean)
saturates nullable and FIRST facts, builds reachable LR(0) kernels, and
propagates lookaheads across closure and shift edges (unioning incoming
lookaheads at shared kernels). Conflict resolution uses the explicit rule
precedence or the first precedence-bearing terminal in the ordered RHS.
Unresolved shift/reduce comparisons keep the shift; tied reduce/reduce
comparisons keep the earlier source occurrence; in the pinned `%nonassoc` branch
a shift becomes an explicit error while the reduction can survive in the same
logical cell.
[Pinned generator](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/tool/lemon.c)

The [logical probe](../../../tools/sqlite-lemon/logical-export.inc) runs
immediately after `FindActions` and compares every kernel, closure item,
lookahead, whole-slot transition, logical action, unresolved conflict count, and
rule shape by symbol name and active source rule index. `check.sh` also verifies
that the identity instrumentation leaves the emitted `parse.c` and error output
byte-for-byte identical to plain Lemon.

The [normalizer](../../../Silmaril/Formats/Lemon/Table/Runtime/Normalize/Defs.lean)
takes native symbol and pre-compression state numbering, chooses default
reductions, creates shift-reduces, simplifies eligible unary nonterminal gotos,
resorts states, and elides trailing auto-reduce states.
[Packed lookup](../../../Silmaril/Formats/Lemon/Table/Runtime/Defs.lean) checks the
signed row offset, bounds, and matching `yy_lookahead` tag. Effective terminal
lookup tries a direct hit (including an explicit error), one fallback, a non-EOF
wildcard, and the row default in that order; a pending reduction bypasses lookup
and returns its rule directly.

The compiled [packed probe](../../../tools/sqlite-lemon/packed-export.inc) copies
Lemon's emitted arrays and unmodified `yy_find_shift_action` /
`yy_find_reduce_action` functions verbatim. The
[Lean table check](../../../tests/formats/sqlite-lemon/LemonTable.lean) compares
every retained state's default, all direct terminal and nonterminal cells, all
effective terminal decisions (including EOF), all present nonterminal gotos,
rule LHS/arity arrays, action-code bounds, and pending-reduction pass-through.
Lemon itself chooses the packed array offsets.

| Grammar | Logical states | Conflicts | Logical rows | Retained / elided | Terminal decisions | Goto hits / cells |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| SQLite default | 867 | 0 | 272,332 | 600 / 267 | 112,200 | 936 / 81,000 |
| SQLite extended | 879 | 0 | 284,441 | 611 / 268 | 114,868 | 949 / 82,485 |
| [Precedence](../../../tests/formats/sqlite-lemon/fixtures/lemon-precedence.y) | 38 | 0 | 660 | 34 / 4 | 918 | 14 / 238 |
| [LALR merge](../../../tests/formats/sqlite-lemon/fixtures/lemon-lalr-merge.y) | 22 | 3 | 214 | 21 / 1 | 252 | 9 / 84 |
| [Lookup](../../../tests/formats/sqlite-lemon/fixtures/lemon-lookup.y) | 8 | 0 | 69 | 5 / 3 | 50 | 2 / 10 |
| [Push](../../../tests/formats/sqlite-lemon/fixtures/lemon-push.y) | 21 | 0 | 184 | 11 / 10 | 187 | 8 / 77 |

The precedence fixture exercises one explicit packed terminal error (`LT` under
`%nonassoc`). The table profile excludes overlapping shifts from distinct slots,
explicit alternatives on a declared token class, chained fallbacks, duplicate
precedence or fallback entries, the start symbol on any RHS, rule-less
nonterminals on a RHS, cyclic unit-rule gotos, and the special `error`
nonterminal.

## Transaction token correspondence

The [independent recognizer](../../../Silmaril/Formats/Sqlite/Sql/Transactions/Lemon/Language/Defs.lean)
accepts lists over BEGIN, DEFERRED, IMMEDIATE, EXCLUSIVE, TRANSACTION,
COMMIT, END, ROLLBACK, ID, STRING and SEMI. A list must contain one or more
semicolon-terminated commands. A bare semicolon is an empty command. BEGIN
allows an optional mode, with DEFERRED as the default. BEGIN, COMMIT/END and
ROLLBACK allow an optional TRANSACTION suffix with an optional name. In the
name position the alphabet supplies ID, STRING and the six keywords that
fall back to ID. Each unnamed transaction contributes one
[transaction AST](../../../Silmaril/Formats/Sqlite/Sql/Transactions/Lemon/Defs.lean).
Named transactions and empty commands contribute no AST.

The [correspondence](../../../Silmaril/Formats/Sqlite/Sql/Transactions/Lemon/Pinned/Thms.lean)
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

## Bounded push and transaction syntax

The [push adapter](../../../Silmaril/Formats/Lemon/Table/Runtime/Push/Defs.lean)
connects normalized tables to the fixed-depth push engine
([`Execution/Defs.lean`](../../../Silmaril/Formats/Lemon/Runtime/Execution/Defs.lean)).
Caller hooks receive the stable `RuleId`, top-first RHS entries, original
lookahead and payload (including EOF), immutable context/extra bindings, and the
current world. A terminal shift-reduce shifts the original major and minor and
stores a pending control; a reduction checks arity and follows the exposed
state's goto, where a compressed goto can schedule another reduction within the
same push. Under the capacity precondition, `runFeed_sound` and `runPush_sound`
([`Execution/Thms.lean`](../../../Silmaril/Formats/Lemon/Runtime/Execution/Thms.lean))
relate any completed `Report` (`shifted`, `accepted`, `rejected`, `overflow`) to
the abstract `Feed`/`Push` trace. Fuel exhaustion (`exhausted`) returns the
committed prefix with the current push unfinished. The push profile excludes
shifting EOF.

Under `--push`, `tools/sqlite-lemon/check.sh` builds both pinned SQLite
amalgamations, verifies their generated `parse.c` matches the standalone `-l`
probe after removing path headers and `#line` directives, inserts observation
macros at counted anchors via
[`trace-lemon-push.awk`](../../../tools/sqlite-lemon/trace-lemon-push.awk) and
[`push-trace.h`](../../../tools/sqlite-lemon/push-trace.h), and replays the outer
driver's actual token stream in
[`LemonPush.lean`](../../../tests/formats/sqlite-lemon/LemonPush.lean). Every
observed push is asserted to remain on the 50-entry inline stack; nested SQLite
parses run normally without interference. Replay compares reduction identity and
original lookahead, shifts, callback/destructor/discard order, and the final
control/major stack on every push (minors are observed through the fixture's
alias and destructor hooks).

| Profile | Streams | Pushes | Reductions (max per push) | Pending gotos | Accept / syntax error / overflow |
| --- | ---: | ---: | ---: | ---: | ---: |
| SQLite default | 12 | 46 | 52 (6) | 18 | 1 / 5 / 0 |
| SQLite extended | 12 | 56 | 68 (14) | 22 | 1 / 3 / 0 |
| [Fixed-depth fixture](../../../tests/formats/sqlite-lemon/fixtures/lemon-push.y) | 6 | 25 | 11 (2) | 1 | 4 / 2 / 2 |

The [native driver harness](../../../tests/formats/sqlite-lemon/LemonPushNative.c)
and [`LemonPush.lean`](../../../tests/formats/sqlite-lemon/LemonPush.lean) separate
parser syntax errors from SQLite execution errors:

- `begin-near-miss`, `rollback-near-miss`, and `release-incomplete` halt at the
  parser with `.rejected` (syntax error).
- `commit-outside` (`COMMIT;`) parses cleanly through the semicolon (`.shifted`)
  and fails only in SQLite execution (`SQLITE_ERROR`, no active transaction).
- `delete-limit` and `ordered-set` are rejected by the parser in the default
  profile (`.rejected`), whereas in the extended profile they shift the
  semicolon and fail later during SQLite semantic/execution checks (missing
  table/function).
- Several valid commands stop at the semicolon in SQLite's driver; feeding an
  explicit EOF to the Lean parser state after replay reaches `.accepted`.

The [transaction syntax algebra](../../../Silmaril/Formats/Sqlite/Sql/Transactions/Lemon/Defs.lean)
projects unnamed `BEGIN` (`DEFERRED`, `IMMEDIATE`, `EXCLUSIVE`), `COMMIT`/`END`,
and `ROLLBACK` commands (with optional `TRANSACTION`). Replay checks this
projection after EOF acceptance on two native streams (`BEGIN IMMEDIATE
TRANSACTION;` and `COMMIT;`) and on five synthetic Lean token streams
(`BEGIN;`, `BEGIN DEFERRED;`, `BEGIN EXCLUSIVE TRANSACTION;`, `END;`,
`ROLLBACK TRANSACTION;`). Because a command reduction can precede a later syntax
error, consumers must check acceptance of the full trace. Named transaction
suffixes (such as `END TRANSACTION txn;`) and savepoint statements are outside
the algebra.

## Certified grammar derivations

`Derives` builds a forest of occurrence-labeled syntax trees. A terminal frame
carries the terminal key that won lookup, while its leaf retains the original
name and payload. A production consumes frames matching its ordered RHS,
including compound slots, and attaches children in source order. Epsilon
productions contribute empty yield. Every successful token push consumes one
raw token, and the explicit EOF supplies its payload to reductions and consumes
no token. The root yields exactly the original stream, so each subtree has a
contiguous token interval within that ordered yield. Callers can carry source
positions in token payloads. [Grammar definitions](../../../Silmaril/Formats/Lemon/Semantics/Defs.lean)

The policy supplies one committed decision per direct cell following precedence
resolution and default selection. A direct error wins lookup just like any
other direct cell. After a miss, a token can take one fallback hit, then a
wildcard hit, and finally the row default. EOF can take its direct cell or the
default. Precedence belongs to the committed cell for the selected key.
Substitution leaves the callback's original lookahead and the stored token
unchanged. [Pinned lookup and shift](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/tool/lempar.c#L549) · [Pinned conflict resolution](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/tool/lemon.c#L1318)

`Policy.check` examines the finite rows, the terminal alphabet with EOF, and
labeled predecessor edges. Each reduction checks the incoming edges backward
only to its RHS length, verifies the ordered slots and checks for a goto after
the pop. At positive depth it rules out the sentinel. `Agreement` supplies
local equality with the abstract `PushTable` decisions, occurrence metadata
and gotos, plus validity of successful targets. These premises suffice for
`run_accepted_iff` on arbitrary token lists. The theorem preserves the full
syntax trace, including each reduction occurrence, its abstract tree and raw
lookahead. A derivation gives the maximum decision count per push. Its space
checks cover shifts and reductions, including epsilon reductions, with the
sentinel counted in capacity. Exhaustion and overflow are distinct interpreter
outcomes. [Certificate theorem](../../../Silmaril/Formats/Lemon/Semantics/Thms.lean) · [Correspondence](../../../Silmaril/Formats/Lemon/Semantics/Execution/Thms.lean)

A shift-reduce edge shifts the raw terminal into a pending control. A goto to
a pending control reduces during the current push. The policy certificates
check code-free unary goto folds. The grammar trees restore the omitted
occurrences, while the abstract trace records the modeled runtime callbacks.
[Pinned compression](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/tool/lemon.c#L5170) ·
[Normalized policy certificates](sqlite-lemon-normalized.md)

For either pinned SQLite profile, fix a positive stack capacity and a
per-call fuel budget. Clean acceptance by the decoded source loop after the
complete token list and explicit EOF is equivalent to a checked policy
`Stream` derivation at that capacity and within that budget. The source
witness keeps every call report and the ordered syntax events. The
derivation gives a syntax tree that yields the original tokens. Exhaustion
remains a separate outcome. The equivalence concerns the checked committed
policy. Unrestricted CFG recognition, native C execution, growable stacks,
C action bodies, and SQLite tokenization are outside its scope.
[Source-loop acceptance and finite bounds](sqlite-lemon-source-loop.md#source-acceptance-and-syntax-trees)

The public grammar-to-source theorem connects the exact ordered survivors
from the pinned grammar to the checked normalization image through the
state permutation. Its bounded derivation uses the policy of that
same normalized input. [Grammar-to-source theorem and reproduction](sqlite-lemon-grammar-source.md)
