# Token sources for explicit-EOF parsers

A logical `Tokenizer` relates an immutable input and a lexical cursor to its
next result. It specifies the token value independently of the provider and
can relate that value to the original half-open slice. The parser's `Push`
sees only a located token or an explicit EOF. The existing symbol transducer
and acceptor composition covers whole-word queries with a flush. This
interface covers demand-driven calls with errors, effects and an early stop.
[Contracts](../../Silmaril/Semantics/Tokens/Driver/Defs.lean) ·
[Stream transducers](../../Silmaril/Semantics/Tokens/Defs.lean)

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
logical tokenizations. [Composition theorems](../../Silmaril/Semantics/Tokens/Driver/Thms.lean)

`Runtime.TokenSource.push` adapts the existing `SourceLoop.BoundedPush`.
`acceptedSequence` recovers Lemon's existing `SourceLoop.Sequence` with
the same final parser state, world, and per-call events. The fixture uses
a functional Lemon engine and separate scanner contract. It checks a resumed
source, token and EOF grants, an accepting reduction, and a syntax stop
with buffered lookahead and an unused suffix. The grammar theorem for
pinned SQLite still requires its syntax hooks, table agreement and bounds.
[Adapter](../../Silmaril/Formats/Lemon/Runtime/TokenSource/Thms.lean) ·
[Fixture](../../Silmaril/Formats/Lemon/Runtime/TokenSource/Tests.lean) ·
[Pinned grammar theorem](sqlite-lemon-grammar-source.md)

SQLite's transaction proof in `Formats/Sqlite/Sql` starts from explicit
tokens. The full `sqlite3RunParser` policy can inject a zero-width semicolon
before major-zero EOF and stop earlier on statement completion, diagnostics,
limits or interrupt. Its setup, cleanup, keyword lookahead and SQL tail
need a separate driver proof. The initial SQLite target is correctness
modulo independently specified local actions. SQLite tokenizer accuracy
and native correctness remain follow-up work.
[Transaction proof](../../Silmaril/Formats/Sqlite/Sql/Transactions/Lemon/Pinned/Thms.lean) ·
[SQLite action contracts](sqlite-lemon-validation.md) ·
[Pinned SQL driver](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/src/tokenize.c#L600)

## IR, native compilation and linking

| Proposed boundary | Inputs and theorem obligation |
| --- | --- |
| `Machine/CBackend/Lir/Bag/Protocol` and `Machine/Lemon/Compilation/TokenSource` | Install the driver, scanner, parser and local providers with disjoint function IDs. Use `Lir.Bag.MethodContract` to derive `Next` and `Push` from actual returns, decoding cursor, token and rights from linear memory. Reuse `IR.BagContract` and `Grammar.Outcome` for parser lifecycle, projecting completed inline pushes through an action/status witness. Prove a driver-entry receipt projection to `Runs`, plus `SourceRefines`, `ParserRefines` and `Frames` independently. |
| `Machine/X86/Lir/Bag` | Start from the same function inventory, named imports, calling signatures and exact compiled definitions. Under a SysV layout and stack bound, extend `X86.Backend.compile_refines` with admitted-entry coverage, finite routed return and a matching Lir run for every native return, preserving bindings, ordered receipts, memory rights, result chunks and events. Reuse Lemon `Validation` for the parser instance. The existing backend theorem concerns its loaded whole program and exhaustion profile. |
| `Machine/Link` and `X86/Link` adapters | `linkUnits_compose` and `FnSpec.validated_compose` already compose ABI-compatible unit safety with import discharge. Instantiate typed interfaces (SysV integer widths, result chunks, token pointer/length and stack/frame conditions) and prove that actual link bindings discharge the source, parser and action imports. Connect linked placement and code ownership to one co-installed bag and lift safety to the finite-return and receipt contract. ABI tags alone supply convention compatibility. |

The current routed runs treat watched providers as leaves with respect to
that watch. A driver-to-parser call can itself call watched allocator or
action providers. A nested receipt relation or proved layered projections
must retain both boundaries and their ordering. For linking commutation,
compare compiling an installed, closed Lir inventory with separately
compiling its units and linking with the same bindings. The target is the
same abstract stop, receipts and final representations up to entry
relocation and private-step projection. The missing argument relates those
two installations and their compatible typed imports and proves total
receipt transport in both routes; generic link safety supplies the
unit-composition part.
[Lir bag](../../Silmaril/Machine/CBackend/Lir/Bag/Defs.lean) ·
[Lemon validation](../../Silmaril/Machine/Lemon/Compilation/Validation/Defs.lean) ·
[x86 backend](../../Silmaril/Machine/X86/Lir/Behaviour/Defs.lean) ·
[Machine link](../../Silmaril/Machine/Link/Contract/Thms.lean) ·
[x86 link](../../Silmaril/X86/Link/FnSpec/Thms.lean)

```sh
lake build --wfail +Silmaril.Semantics.Tokens.Driver.Thms \
  +Silmaril.Formats.Lemon.Runtime.TokenSource.Tests
```
