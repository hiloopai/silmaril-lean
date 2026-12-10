# Token sources for explicit-EOF parsers

A logical `Tokenizer` relates an immutable input and a lexical cursor to its
next result. It specifies the token value independently of the provider and
can relate that value to the original half-open slice. The parser's `Push`
sees only a located token or an explicit EOF. The existing symbol transducer
and acceptor composition covers whole-word queries with a flush. This
interface covers demand-driven calls with errors, effects and an early stop.
[Contracts](../../../Silmaril/Semantics/Tokens/Driver/Defs.lean) ·
[Stream transducers](../../../Silmaril/Semantics/Tokens/Defs.lean)

- `committed` is the start of the unused suffix, including any buffered
  lookahead. `inspected` is the read or buffer frontier. The offsets are
  monotone and bounded by the input length. A source can commit layout before
  a token or physical end. Each ordinary token has a nonempty original
  slice. A resumption can change only lexical state, for example when
  traversing a finite schedule of empty chunks. Tokens and resumptions
  decrease a source-specific natural-number rank.
- The source's physical end grants an EOF push. The driver pushes EOF once,
  after the preceding tokens have shifted. A shift on EOF or acceptance
  during an ordinary push gives `invalidResponse`. Lexical, syntax,
  semantic, and source and parser resource failures have distinct outcomes.
  Source resource failure preserves the committed cursor and lexer state.
  A step budget exhausted by an interpreter is outside the completed-call
  relation. Local totality must establish real returns on admitted states.
- The port grants only the delivered token or EOF and releases that grant
  on the push's return, including errors. The grant can express an owned
  value or the right to borrow the original bytes across the full call.
  Stack entries or actions retaining a reference need their own rights in
  the parser representation. Each call frames the other component's
  representation. The driver schedules no source pull after a terminal
  push. Provider proofs govern reads within a call and relate actual reads
  to the cursor and source observations.

`Runs.refines` establishes those handoffs for each finite protocol run and
preserves the stop, ordered call batches and represented final states.
`Runs.finite` gives a finite execution under local totality and the source
rank. `Runs.accepted` factors acceptance into a successful tokenization
through physical end and a token-parser derivation for those same tokens.
The contracts allow nondeterminism and make no completeness claim for all
logical tokenizations. [Composition theorems](../../../Silmaril/Semantics/Tokens/Driver/Thms.lean)

`Runtime.TokenSource.push` adapts the existing `SourceLoop.BoundedPush`.
`acceptedSequence` recovers Lemon's existing `SourceLoop.Sequence` with
the same final parser state, world, and per-call events. The fixture uses
a functional Lemon engine and separate scanner contract. It checks a resumed
source, token and EOF grants, an accepting reduction, and a syntax stop
with buffered lookahead and an unused suffix. The grammar theorem for
pinned SQLite still requires its syntax hooks, table agreement and bounds.
[Adapter](../../../Silmaril/Formats/Lemon/Runtime/TokenSource/Thms.lean) ·
[Fixture](../../../Silmaril/Formats/Lemon/Runtime/TokenSource/Tests.lean) ·
[Pinned grammar theorem](sqlite-lemon-grammar-source.md)

SQLite's transaction proof in `Formats/Sqlite/Sql` starts from explicit
tokens. The full `sqlite3RunParser` policy can inject a zero-width semicolon
before major-zero EOF and stop earlier on statement completion, diagnostics,
limits or interrupt. Its setup, cleanup, keyword lookahead and SQL tail
need a separate driver proof. The initial SQLite target is correctness
modulo independently specified local actions. SQLite tokenizer accuracy and validation of a concrete SQLite native
artifact remain follow-up work.
[Transaction proof](../../../Silmaril/Formats/Sqlite/Sql/Transactions/Lemon/Pinned/Thms.lean) ·
[SQLite action contracts](sqlite-lemon-validation.md) ·
[Pinned SQL driver](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/src/tokenize.c#L600)

## Typed bag boundary

The implementation ladder starts with a declarative contract, followed by an
abstract bag, concrete high-level bags, concrete low-level bags, and assembly.
Each rung supplies its own body representation and runner. The operations
interface uses the existing request-indexed interaction signature. Its
`Contract` states who may call and which returns are allowed. Its `Runner`
supplies actual returns, public observations and ordered import receipts.
`Runner.Satisfies` requires a finite return for each admitted invocation
and checks every admitted return. Each bag can use the existing function
inventory for named roots and import bindings.
[Typed call boundaries](../../../Silmaril/Semantics/FunctionBag/Operations/Defs.lean) ·
[Function inventories](../../../Silmaril/Semantics/FunctionBag/Defs.lean)

At the source and parser exports, `Driver.signature` types the reply to
`next` as `PullResult`, and types the reply to `push` as `PushResult`.
`BagRunner.next` and `BagRunner.push` project an abstract or concrete
runner into C1 call relations. The existing `SourceRefines`,
`ParserRefines` and `Frames` relate those projections to the declarative
model. A high-level Lemon bag can import `Actions.signature`, whose
reduction returns a semantic value and whose remaining hooks return
`Unit` while updating the world and reporting effects. `Actions.handler`
adapts either an action contract or the public projection of its installed
runner to the existing lifecycle. `Actions.Receipt` keeps the typed
request, reply, world transition and observations for
`Runner.RespectsImports` to validate before projection.
[Driver operations](../../../Silmaril/Semantics/Tokens/Driver/Operations/Defs.lean) ·
[Lemon actions](../../../Silmaril/Formats/Lemon/Runtime/Actions/Defs.lean)

The high-level bag interface and its validated Lir transfer are described in
[Driver bags](sqlite-lemon-driver-bags.md).

## Installed Lir and SysV entries

The external client can use the installed Lir exports or the corresponding
validated and linked SysV entries. The Lir adapter checks installation,
progress, receipt matching and the independent action contracts at each call.
The native adapter binds two actual entries to one relocated artifact and
uses the same handoff and observation contract. An installed driver entry
requires a body-level proof of the sequencing and its exits.
[Integration guide](lemon-token-pipeline.md) ·
[SysV bag linking](../compilers/lir-sysv-bag-link.md)

```sh
lake build --wfail +Silmaril.Semantics.Tokens.Driver.Thms \
  +Silmaril.Formats.Lemon.Runtime.TokenSource.Tests \
  +Silmaril.Formats.Lemon.Runtime.Actions.Tests
```
