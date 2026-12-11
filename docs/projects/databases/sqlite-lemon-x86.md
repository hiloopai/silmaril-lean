# SQLite's growable Lemon parser on x86-64

`Silmaril.Machine.Lemon.Compilation.ValidCompilation` specifies compiled
Lemon methods against a grammar machine, an action handler and an allocator
policy. `Silmaril.Machine.SQLite.Parser.Lemon.ValidStandaloneCompilation`
specializes it to the default, standalone SQLite parser at revision
`1e4e45df2465b56feeccc75f413be502768f95a9`. It covers growable stacks, including
failed allocation and configured depth limits. There is no theorem that
SQLite's generated machine code satisfies this proposition yet.
[Generic specification](../../../Silmaril/Machine/Lemon/Compilation/Defs.lean) ·
[SQLite instantiation](../../../Silmaril/Machine/SQLite/Parser/Lemon/Defs.lean) ·
[Source and generator hashes](../../../tools/sqlite-lemon/pins.json) ·
[Proof reuse through Lir validation](sqlite-lemon-validation.md)

## Calls and ownership

The parser and its providers execute the public `Str9FsXN.step` x86 model in
low canonical Linux user memory. `Native.Run` starts at a bound entry and
requires a finite first return through a decoded `ret` to the caller's real
return address. Every instruction uses that same step function, including
instructions in allocator callbacks. At each watched boundary the run
checks a direct or indirect `call`, the actual callee address and fallthrough,
the aligned stack and return slot, and the return ABI. The bounds frame
each step. The method and its callbacks preserve the System V callee-saved
GPRs and FS base; callbacks also have their own upper scratch bound, below
their return slot and caller locals. The profile assumes clear DF, x87 mode
and fixed FP controls, as instructions changing them are outside this subset.
The x86 semantics enforce mapped permissions on reads and writes. The
contract adds a logical write frame and tracks ownership at API and allocator
boundaries. It gives no intra-call temporal memory-safety or read-isolation
theorem. `Native.Total` requires a returning run and the postcondition on
every such run. A fault, unsupported instruction or infinite loop cannot be
used to witness the postcondition.
[Native execution](../../../Silmaril/Machine/Lemon/Native/Defs.lean) ·
[Frame and stuck-state theorems](../../../Silmaril/Machine/Lemon/Native/Thms.lean) ·
[System V ABI](https://gitlab.com/x86-psABIs/x86-64-ABI)

The method preconditions use a ledger of raw or live objects, their storage
rights, their current stacks, and the supplied interpretation of the action
world. Init turns raw aligned storage into a live object. A borrowed block can
be larger than the object, and its suffix is framed. Push uses a live object,
its stored context, and the caller's token rights. Finalize cleans up semantic
values top first, releases an external stack if present, and returns raw
storage. A subsequent Init can reuse that storage. Free requires a live,
heap-owned object and a supplied release pointer in its allocation domain.
It finalizes before calling the outer release callback and removes the object
from the ledger. Other registered objects and their stacks are disjoint and
framed, including through allocator calls. Parser access is sequential and
non-reentrant. The caller supplies allowed writes for semantic effects and
free arena storage, disjoint from the framed objects and CPU scratch stack.

Alloc takes an outer allocation function pointer and requests exactly
`sizeof(yyParser)`. A null return can record allocator-world effects and
acquires no storage. Success returns an aligned, writable fresh block and
initializes it. The outer free pointer takes only the object handle. The
generated stack hooks use the parser's stored `Parse *` and its stack
allocator domain. On a full shift or empty reduction, the parser first
queries that context's depth limit. It attempts
`min (2 * oldCapacity + 100) limit` entries only if that increases capacity.
SQLite's initial capacity is 50 entries including the sentinel, and the
default configured maximum is 2500. The first resize receives a null
pointer, and the parser must establish the representation of the copied
live entries at the new base. Reallocating an external stack can keep or
move it and must preserve its old bytes in the returned block. Failure
retains the old allocation and drains the live entries before the overflow
hook. Limit rejection calls no resize function. The parser's base, top and
inclusive end pointers are related to the current stack at every API return.
[Generated template](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/tool/lempar.c) ·
[SQLite hooks](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/src/parse.y)

For a fixed concrete starting state and image, instructions are deterministic.
The abstract allocator can allow success and failure, but each run matches
the actual callback result, address, size and ordering. The handler supplies
the effects of reductions, acceptance, syntax errors, discards, and overflow.
The representation relates those effects to the machine world, and the
observation relation says which ordered semantic events are observable for a
call. Functional `Runtime.Hooks` can give a deterministic action
interpretation. Accept and overflow do not invoke a destructor for the
attempted input, so the supplied action and resource model must account for its
disposition. Tokenization, the final synthetic semicolon and the higher-level
driver's stopping rule are outside the parser object API.
[Runtime contract](lemon-runtime.md) ·
[SQLite driver](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/src/tokenize.c)

## Standalone bindings and representations

| Export | System V inputs and result |
| --- | --- |
| `sqlite3ParserInit` | `rdi` storage, `rsi` context |
| `sqlite3ParserAlloc` | `rdi` pointer to `void *(*)(u64)`, `rsi` context, result in `rax` |
| `sqlite3Parser` | `rdi` object, low 32 bits of `rsi` major, `rdx` token text, low 32 bits of `rcx` token length |
| `sqlite3ParserFinalize` | `rdi` object |
| `sqlite3ParserFree` | `rdi` live heap object, `rsi` pointer to `void (*)(void *)` |
| `sqlite3ParserFallback` | Terminal code in `edi`, direct fallback code or 0 in `eax` |

The parser has no extra argument and its Free wrapper requires a nonnull
object. EOF uses code zero and still carries the two Token chunks. Token
uses a 64-bit pointer and an unsigned 32-bit length, with padding ignored.
The caller provides a readable first byte even for zero length, because the
syntax error action can inspect it. The entry minor masks padding, and
the supplied SQLite semantics interpret the non-token union members and
`Parse *` resources. The default profile is standalone LP64 with
`NDEBUG`, `YYNOERRORRECOVERY` and `YYPARSEFREENEVERNULL`, without coverage,
stack-peak instrumentation, or amalgamation. The layout and export
signatures are covered by the existing native probe.
[Probe](../../../tests/formats/sqlite-lemon/LemonAbi.c)

`Tables.FromSource` checks the pinned `parse.y` digest and uses the public
reader, construction and normalization functions. `Tables.PackedAgrees`
relates the numbered states and rule occurrences to the generated actions,
defaults, direct terminal and goto slots, rule shapes, and fallback data.
`Artifact.Bound` checks the exact supplied ET_REL bytes and digest, symbol
kinds and placements, relocates with `Unit.image`, and requires the selected
code and all eight packed arrays to be present at the bound locations.
This makes table-array identity and semantic correspondence obligations
independent of matching names. The six exports are global functions,
and the three stack hook names are local functions. The expected build
preserves the hook call boundaries. A compiler that inlines, tail-calls
or changes the ABI of those hooks needs a different boundary argument.

A native probe compiled the pinned generated default sources with GCC
14.2.0 (Debian 14.2.0-19), using the standalone ABI probe as the translation
unit. It checked the names and section types with `nm` and `readelf`, and
checked direct versus indirect calls with `objdump`. The resulting object
SHA-256 was
`627d3aaaa0eec878ed21200e3521c2b5f5c4c286674a85922747a3511e5f7d97`.
This records one provenance check. The proposition takes the selected
artifact and its digest as data. The following options were used after
generating `sqlite3.c` with `configure --disable-shared --disable-tcl` and
`make sqlite3.c` in the build directory.

```sh
cc -D_GNU_SOURCE -D_HAVE_SQLITE_CONFIG_H -DBUILD_sqlite -DNDEBUG -O2 -march=x86-64 \
  -fno-pic -fno-pie -fno-inline -fno-ipa-cp -fno-ipa-sra \
  -fno-optimize-sibling-calls -fno-merge-constants -fno-asynchronous-unwind-tables \
  -fno-unwind-tables -fno-stack-protector -fcf-protection=none \
  -I "$build" -I "$sqlite/src" -c "$silmaril/tests/formats/sqlite-lemon/LemonAbi.c" \
  -o "$build/parse-boundaries.o"
```

## Obligations for a binary theorem

A future theorem needs provenance for the chosen compiler output,
a table/placement witness, a concrete action, context and allocator
interpretation, admitted entry states, and proofs of first return and
refinement for the parser with its providers. `Artifact.InExecutable` can
relate that artifact to a validated static ELF and its actual import
valuation. Loading must establish the mapped code and table permissions and
caller frame. The existing `FnSpec` transfer is step-indexed safety, which
can help prove local obligations. A proof using it still needs a termination
argument, and a bridge to the native parser and callback observations. The
present statement makes no assumption about a future grammar correctness
result. Dynamic relocation and interposition, alternate configurations
including amalgamation, unsupported instructions, and an implementation of
SQLite's action-world interpretation are outside this instance.
[ELF transfer](lemon-runtime.md#transferring-an-et_rel-contract-to-an-executable) ·
[Link validator](../../../Silmaril/Machine/Link/Validate/Thms.lean)
