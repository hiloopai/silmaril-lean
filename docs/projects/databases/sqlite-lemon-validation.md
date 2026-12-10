# Validating compiled Lemon parser bags

The target is full correctness of the pinned SQLite parser, initially
modulo independently specified SQLite semantic actions. The parser-control
theorem should account for table decisions, stack and object ownership,
allocation and failure paths, and the order and arguments of action calls.
For an API that starts with SQL text, it must also account for the tokenizer
and the driver that supplies those calls. Clients can then use the action
contracts to interpret the resulting SQLite state and effects. Proving the
concrete actions against their contracts discharges that assumption.

Prove the parser lifecycle against a canonical Lir bag once. For each new
SQLite build, bind the relocated code and table bytes and prove that the
installed assembly implements those same Lir definitions. The transfer
theorem produces the existing x86 parser contract. A proof for an independently
lifted Lir program needs a refinement to the canonical program before it can
reuse the canonical proof.

```mermaid
flowchart LR
  G["Lemon grammar and allocator policy"] -->|"prove IR.BagContract once"| I["Canonical Lir definitions and provider contract"]
  H["Independent SQLite action contracts"] --> I
  A["Each linked SQLite build"] -->|"prove Validation for its loaded bytes"| I
  I -->|"Validation.sound"| N["Native public entry contract"]
  N -->|"Driver.runs and caller invariant"| D["Explicit pushes and EOF"]
  D -->|"InlineSyntax and source theorem #6076"| T["Grammar derivation and original token yield"]
```

## Interfaces

- The grammar lifecycle defines `Grammar.Outcome` for Init, Alloc, Push,
  Finalize, Free and Fallback. It uses the grammar machine, action handler, parser ledger, layout, and
  allocator policy. Each execution model supplies a `Grammar.CallModel`
  for actual provider receipts. `Grammar.Outcome.transport` preserves a
  derivation under pointwise receipt refinement, preserving the final
  abstract state, event order and call order. `Grammar.Feed.toFixedInline`
  projects a push with inline storage and no allocator calls to the
  original fixed-capacity abstract runtime with the same handler. The native
  specialization keeps the `Compilation.ValidCompilation` entry point and
  its SysV representation, ownership, arena, scratch and reserved-byte
  conditions.
  [Grammar lifecycle](../../../Silmaril/Machine/Lemon/Grammar/Defs.lean) ·
  [Native specialization](../../../Silmaril/Machine/Lemon/Compilation/Defs.lean)
- The Lir bag installs the selected definitions at their concrete function
  numbers in one program. The export map selects a member of that inventory.
  `Bag.ofInventory` draws the bodies from a `Semantics.FunctionBag`
  inventory. Installation checks the actual program table. The
  per-method contract requires successful `Prog.start`, a finite routed
  return, and correctness of every such return. An internal call runs with
  Lir's real activation stack. A provider call records the actual argument
  and result words and linear memory at entry and resume. The behavior
  theorem uses deterministic `Lir.step` to exclude traps, stuck execution
  and divergence. `IR.BagContract` adds the grammar lifecycle, ABI-word
  projection, entry and exit representation, ordered semantic events, and
  framing outside the permitted linear-memory write set. Its storage
  predicate describes allocation rights inside flat Lir memory.
  [Lir method and bag](../../../Silmaril/Machine/CBackend/Lir/Bag/Defs.lean) ·
  [Behavior theorem](../../../Silmaril/Machine/CBackend/Lir/Bag/Thms.lean)
- The assembly bag binds each export's decoded entry instruction to a
  `Machine.Link.Contract.Image` through the parser's `Entries` map.
  `AssemblyBag.Run` executes the loaded bytes through `Str9FsXN.step`.
  Each ordinary retirement must start in owned executable code. Watched
  direct stack hooks and indirect outer allocator callbacks cross actual
  call and return boundaries. Each provider runs in its declared
  executable image, disjoint from parser code, within the original
  per-step write bounds. Ordinary calls within either side run normally.
  Provider bodies have no nested watched calls or parser reentry in this
  scope. An internal helper may belong to an owner's code scope. In
  particular, ownership slices can split a linked section containing both
  parser code and a watched local stack hook.
  [Assembly bag](../../../Silmaril/Machine/Lemon/Compilation/Bag/Defs.lean)
- Validation quantifies over each native entry admitted by the independent
  ABI, representation, frame and readiness conditions. The
  witness must produce a related IR entry and, given a finite IR return,
  exhibit a finite nonfaulting native run. Every admitted native
  first-return must match an actual return of the canonical IR, with
  return ABI, ordered provider identity and receipts, and related final
  memory, result and effects. This direction preserves all permitted
  outcomes, including allocator failure and its world changes. The
  representation adequacy premises transfer logical ownership and each
  observed event list. Given these facts, the theorem constructs both
  the existence and universal postcondition of `Native.Total` via
  `AssemblyBag.Contract.toValidCompilation`.
  [Validation](../../../Silmaril/Machine/Lemon/Compilation/Validation/Thms.lean)

The public C-backend Lir used by the x86 backend has byte-addressed
linear memory, explicit direct calls and returns, and distinct behaviors
for trapping, getting stuck or diverging. Indirect native
callbacks are represented by bindings to concrete direct Lir providers.
For a fixed installation the theorem covers the admitted callbacks for
which the binding, scope and trace obligations hold. A proof can quantify
over installations satisfying an independently specified provider
contract and instantiate it at link time. In either case the closure
requires actual provider bodies and matching receipts. Progress requires
finite execution of the co-installed bodies, including at callback sites.
ABI integer chunks ignore the upper bits of 32-bit values. Addresses,
memory contents and permissions must satisfy the chosen representation.
[x86 Lir execution proofs](../../../Silmaril/Machine/X86/Lir/Behaviour/Defs.lean)

x86 TVIR models read-only memory and byte output. Bir9 provides checked
symbolic lifting for covered instruction listings. Decompile certificates
support kernel proofs of fetch and retirement for their instruction
profile. These can supply local evidence. The existing Lir backend proof
covers its own compiler, ISA and exhaustion profile. Link function specs
and function contracts give additional ABI, image and safety infrastructure.
Each build still needs a proof for this execution boundary, including target
progress, actual imports, and receipt and effect adequacy. Native
instructions and provider code must fall within the `Str9FsXN` execution
profile. A build with unsupported instructions or providers that execute
syscalls needs a further semantics argument. The interface preserves ordered provider receipts and ordered semantic events. A single
physical trace interleaving ordinary instructions, provider calls and C
action events would require additional observation evidence.
[x86 TVIR](../../../Silmaril/X86/TVIR/Core.lean) ·
[Bir9](../../../Silmaril/X86/Bir9/Thms.lean) ·
[Decompile certificates](../../../Silmaril/X86/Decompile/Cert.lean) ·
[Link function specs](../../../Silmaril/X86/Link/FnSpec/Defs.lean) ·
[Function contracts](../../../Silmaril/X86/FnContract/Defs.lean)

## SQLite action contracts

`Runtime.Handler` is the action boundary used by `Grammar.Feed` and
`Cleanup`. SQLite instantiates it with a stable `Parse *` context and a
unit extra argument, since the pinned build has no `%extra_argument`.
The modeled world `W` holds the state and ownership that actions may
affect, including state reachable through `Parse *` and the database
handle. Each action relates a pre-world to a post-world and supplies an
ordered list of observations of type `O`. A reduction also supplies its
LHS semantic value. `contextReady` and `inputRights` describe access to
the context and token bytes. `actionBytes`, `ownsValues`, and `worldAt`
relate the active union members, live values, and world to the machine
state. `worldWrites` declares the permitted write footprint and
`effectsAt` relates the event list to the execution endpoints.
[Handler and cleanup](../../../Silmaril/Formats/Lemon/Runtime/Defs.lean) ·
[SQLite action, representation and effect parameters](../../../Silmaril/Machine/SQLite/Parser/Lemon/Defs.lean)

| Boundary | Inputs and local result |
| --- | --- |
| `reduce` | The selected rule occurrence, the top-first RHS entries, the current lookahead, and the context and world. It produces one LHS value and accounts for RHS values that are moved, consumed, or destroyed, including destructor calls generated inside reduction cases. |
| `accept` | The bindings and world. The hook has no root or lookahead parameter. The pinned grammar has no custom `%parse_accept` block. The controller establishes the accept decision and stack transition. The ownership proof still accounts for the removed root. |
| `syntaxError`, then `discardInput` | Each receives the offending input and the context. The first records the diagnostic and associated state changes. The second accounts for relinquishing that input. The pinned error code may inspect the first byte even for a zero-length token. |
| `discard` | The bindings and one live stack entry, including its major symbol and minor value. The selected destructor consumes or releases the resources it owns, or is a no-op for a symbol with no destructor. The generic interface allows the extra binding to be absent before the first push. |
| `overflow` | The bindings and the world after cleanup of the live entries. It specifies the diagnostic and state changes, such as reporting the recursion limit when no error has been reported. It has no current-input parameter. The control and ownership proof must account for that input's disposition. |

The generated controller decides when to invoke these relations and in
what order. Init and Alloc establish the live object and sentinel.
Finalize and Free run entry cleanup top first, release any external stack,
and update object ownership. Syntax error calls the error hook and discards
the attempted input in the pinned no-recovery profile. Stack overflow runs
entry cleanup before its hook. The default profile has no separate
`%parse_failure` path. These sequencing facts belong to the parser and
allocator proof. [Shared lifecycle and stack-growth rules](../../../Silmaril/Machine/Lemon/Grammar/Defs.lean) ·
[Pinned SQLite actions](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/src/parse.y) ·
[Pinned Lemon template](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/tool/lempar.c)

For example, the body of `cmdx ::= cmd` calls `sqlite3FinishCoding`. Its
contract must account for the effects on the prepared statement through
`Parse *`. The destructor for `select` calls `sqlite3SelectDelete`
with the database handle and the semantic value it is relinquishing.
[Pinned reduction](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/src/parse.y#L176) ·
[Pinned destructor](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/src/parse.y#L531)

State each action contract over the supplied operands and the resources it
may read, modify, transfer, or release. For each reachable call, the
control proof must establish that precondition and re-establish its
invariant for every result that the action contract permits on return.
The assumed provider must make finite progress at that boundary. An
allocation inside an action belongs in its local contract, including
failure and ownership effects. Parser object and stack allocation still
use the separate outer and stack-provider contracts.
The handler can report an error or OOM and update `W`, which the driver
may later read. The controller derives the selected rule and arity, stack
transition, goto, subsequent decisions, and parser-control result from its
own execution and tables. A local action premise must never assert
successful parsing or supply that control derivation. `Grammar.Feed`
records control events itself and wraps the handler's observations in
`Event.effect`. The existing composition theorems already quantify over
the handler through the grammar specification. A canonical SQLite
control proof should use that parameter with explicitly stated action
preconditions and postconditions. `InlineSyntax.push` is a separate
obligation about a complete push and must be justified by the controller
and the action abstraction together. [Shared runtime rules](../../../Silmaril/Machine/Lemon/Grammar/Defs.lean) ·
[Composition theorem](../../../Silmaril/Machine/Lemon/Compilation/Validation/Thms.lean)

To discharge the action assumption, prove that each concrete reduction
case, hook and destructor executes finitely without fault on its admitted
inputs and that every return implements its local contract, including
allowed failure paths. Relate the active union member and `Parse *`
representation to the logical values and world. Establish the ownership
transfers, cleanup, and framing of unrelated values, the parser control
state, and caller memory. Justify helper contracts and the ABI at real call
boundaries. Connect the actual diagnostics, status updates, and
relevant semantic outputs to `effectsAt` and to the selected syntax
observations. For actions emitted inline, prove the corresponding region
of the reduction or hook body at those boundaries. [SQLite representation parameters](../../../Silmaril/Machine/SQLite/Parser/Lemon/Defs.lean) ·
[Observation adequacy](../../../Silmaril/Machine/Lemon/Compilation/Validation/Defs.lean)

## SQLite and the syntax API

`StandaloneValidation.sound` delivers `ValidStandaloneCompilation` at the
pinned default standalone build profile. It uses
`Tables.FromSource`, `Tables.PackedAgrees` and `Artifact.Bound` for the
source digest, normalized and packed tables, ET_REL bytes and digest,
symbol addresses, relocation, ownership and all six exports.
`Artifact.InExecutable` is available to bind the selected object and
import valuation to a particular linked executable.
`Semantics.grammar_artifact_independent` checks that changing only the
native artifact leaves the canonical grammar contract equal.
[SQLite validation theorems](../../../Silmaril/Machine/SQLite/Parser/Lemon/Validation/Thms.lean) ·
[Default standalone profile](sqlite-lemon-x86.md)

1. A single admitted push yields the actual first-return event and
   allocator traces, the next represented live parser, and the SysV
   return. The same method rule covers allocation failure, teardown,
   fallback, and the growable-stack paths.
2. `Driver.runs` sequences real caller preparations and returns.
   Its invariant covers the remaining calls, including representation,
   input rights, and ownership after each return. `Driver.pushRequests`
   explicitly schedules each token and one EOF. Clients establish the
   next-entry invariant, including any decision to stop after a
   nonshift. This is an API sequencing theorem for supplied tokens.
3. `InlineSyntax.source_accepted_of_runs` constructs the exact source
   acceptance report for an observed clean stream.
   `InlineSyntax.grammar_of_runs` applies the pinned grammar theorem to it. The per-call `InlineSyntax.push`
   hypothesis relates the actual token and abstract parser/action
   observations to a bounded return of the pinned source table at the
   inline capacity of 50 entries including the sentinel. The proof
   composes these witnesses in order, checks a shift for each token and
   acceptance at EOF, and gives the grammar derivation with the same
   syntax trace and original token yield. The premises require inline
   representation across the calls, no allocator calls, no overflow,
   the syntax action abstraction, and a per-call source fuel bound.
   [#6076](https://github.com/hiloopai/silmaril-lean/pull/6076)

## Remaining parser-control integration

The checked results are the generic transfer and sequencing theorems and
the conditional inline syntax consequence. The small fixture executes a
real Lir provider call and shows that a trap satisfies a universal claim
over returns while failing the method contract. [Fixture](../../../Silmaril/Machine/CBackend/Lir/Bag/Checks.lean)

The pinned standalone engine still needs a canonical Lir implementation
and control proof, along with validation of each linked artifact. That proof
must cover the growable stack and its limit check, initial growth, resize
with a retained or moved block, allocation failure, overflow cleanup, and
release. It must also cover the modeled syntax-error and lifecycle paths.
The inline grammar result provides a checked case for clean, bounded runs.
A growable grammar-level result needs a connection from the growable
control invariant to the grammar semantics and a specification for the
exceptional outcomes. These obligations remain when action bodies are
abstract. [Native growable contract](sqlite-lemon-x86.md) ·
[Fixed-capacity grammar theorem](sqlite-lemon-grammar-source.md)

For SQL text entry through `sqlite3RunParser`, prove which token codes and
`Token` slices reach the engine, including lifetimes and lengths, lexical
errors, and profile-dependent keyword and comment handling. The driver
may inject a zero-length semicolon before delivering major code zero for
EOF, and may stop earlier on a parser status, lexical error, length limit,
or interrupt. It owns setup and teardown and exposes status, diagnostics,
and the SQL tail. A proof at a higher public API must also connect that
API's inputs and results to this driver boundary. `Driver.pushRequests`
describes a supplied token schedule with explicit EOF. The actual driver
must be shown to implement the appropriate schedule and stopping rule.
[Pinned tokenizer and driver](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/src/tokenize.c#L600)

## Reproduce

```sh
lake build --wfail +Silmaril.Machine.CBackend.Lir.Bag.Checks \
  +Silmaril.Machine.Lemon.Compilation.Driver.Thms \
  +Silmaril.Machine.SQLite.Parser.Lemon.Thms \
  +Silmaril.Machine.SQLite.Parser.Lemon.Validation.Thms
lake env lean -DwarningAsError=true tests/formats/sqlite-lemon/ValidationAudit.lean
make sqlite-lemon-check
```
