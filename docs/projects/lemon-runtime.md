# Lemon parser objects and linked ELF

## Fixed-depth runtime contract

[Defs](../../Silmaril/Formats/Lemon/Runtime/Defs.lean) takes a grammar machine and action
handler as parameters. The machine supplies shift, reduce, accept and error
decisions. A feed may reduce several times against one lookahead. The handler
supplies the semantic value, resource effects and observations of its actions
and destructors. EOF is major code 0 in C and still has a minor argument.
Initialization context stays bound across calls. An optional extra argument
belongs to a feed, and cleanup can use the most recently stored argument.
A build without either parameter can use `Unit` and omit its field. Bindings
are stable in this profile, while handlers may mutate what the bindings reference.

The model covers a positive fixed `YYSTACKDEPTH` with
`YYNOERRORRECOVERY` and no error symbol. It excludes debug tracing, coverage,
stack-peak instrumentation and concurrent or reentrant access to the same object.
The effects at each finite return follow the template.

| Path | Stack and effects |
| --- | --- |
| Init | Set state and major to zero at the sentinel. Top and base point to it. End points to the last inline slot. Init leaves the sentinel minor and the extra-argument field unspecified. |
| Syntax error | Run the error hook, then discard the lookahead. The stack at the point of error stays live. |
| Accept | Pop the sole root above the sentinel and run the accept hook. The template does not call a root or lookahead destructor here. Actions must account for their values. An initialized engine at the sentinel can receive another feed if its context satisfies the caller's protocol. |
| Fixed overflow on shift or empty reduction | Drain the live stack from the top, then run the overflow hook. The template does not call a destructor for the attempted lookahead on this path. |
| Finalize / Free | Finalize relinquishes remaining live entries top first, including a no-op for symbols with no destructor. It does not reset the C top field. The contract returns raw storage and requires Init before another feed. Free then calls the supplied outer release callback. |

[Memory.Defs](../../Silmaril/Formats/Lemon/Runtime/Memory/Defs.lean) describes bounded,
aligned byte regions with logical active-object and release tokens. Live slots
own semantic values through the handler world and carry byte representations of
the state, major and active minor member. The minor encoding can mask padding
and inactive bytes. Slot 0 owns no minor. The frame preserves bytes outside
`sizeof(yyParser)` and tokens for other objects. The callback specifications
separately describe their allocator-domain world effects. The callbacks are
passed at each wrapper call. The logical release token records the domain
required for pairing. Allocation can return null with callback effects and
without acquiring a block. A free build with a null guard can return before
invoking the callback. The guarded branch is disabled by
`YYPARSEFREENEVERNULL`.

Init/Finalize also support a borrowed block with a size at least the configured
`sizeof(yyParser)` and the required alignment. The size is a precondition on
caller memory. The C call takes no size, and parser capacity is a compile-time
count of stack entries including the sentinel. Finalize leaves the caller's
block available and preserves the byte suffix outside the parser object. The
`*_ENGINEALWAYSONSTACK` build removes the Alloc/Free pair. Fallback is a table query independent of the parser object.

[Theorems](../../Silmaril/Formats/Lemon/Runtime/Memory/Thms.lean) prove stack bounds over
feeds and traces, inline slot bounds, incompatibility of raw and live storage,
and restoration of the byte and token footprint by a direct Alloc/Free pair
using the allocation domain. [Tests](../../Silmaril/Formats/Lemon/Runtime/Tests.lean)
exercise acceptance and reuse, syntax error, overflow, both allocation outcomes,
the configured null-free restriction and caller storage reuse. These results
are about the Lean relations. A byte-to-machine refinement and an instantiation
for SQLite's grammar and C actions remain open.

## Native layout evidence

The [pinned SQLite checks](sqlite-lemon.md#pin-and-checks) compile the standalone
generated parser in both profiles. The C checks assert the wrapper types and
Linux x86-64 LP64 layout. `nm` checks the six actual exports, including the
Alloc and Free pair that the amalgamation omits. The fixed-depth native
fixture checks callback size, null allocation, guarded null free, successful
allocation/free, borrowed reinitialization, and preservation of the caller's
byte suffix. [Standalone C probe](../../tests/formats/sqlite-lemon/LemonAbi.c) ·
[Fixed fixture](../../tests/formats/sqlite-lemon/fixtures/lemon-push.y)

| Item | Checked Linux x86-64 layout |
| --- | --- |
| `yyParser` | Size 1232, alignment 8. Top pointer at 0, `Parse *pParse` at 8, end pointer at 16, stack base pointer at 24, inline array at 32. |
| `yyStackEntry` | Size 24, alignment 8. Two-byte action and major at 0 and 2, 16-byte minor union at 8. |
| `Token` | Size 16, alignment 8. Text pointer at 0, 32-bit length at 8. |

The System V AMD64 calling convention for the checked C signatures places
the push handle in `rdi`, the major `int` in `esi`, and the two integer
eightbytes of `Token` in `rdx` and `rcx` (the low 32 bits hold the length).
Alloc takes a `void *(*)(u64)` and a `Parse *` and returns a pointer in `rax`.
Init takes the handle and `Parse *`. Finalize takes the handle, and Free adds
a `void (*)(void *)`. SQLite declares `%extra_context` and omits
`%extra_argument`. Lean leaves the layout, encodings and ABI parametric.
[System V AMD64 ABI](https://gitlab.com/x86-psABIs/x86-64-ABI) ·
[Pinned grammar](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/src/parse.y)

SQLite sets `YYNOERRORRECOVERY` and `YYPARSEFREENEVERNULL` and has 50 initial
inline entries. The grammar's `%realloc` and `%free` enable `YYDYNSTACK`.
A growth model needs to track the external block, its allocator domain and
the context-dependent size limit. The first resize copies inline entries
into a new block. Later resizes may move the block and must rebase top and
end. Failed resize preserves the old storage through overflow cleanup.
Finalize releases an external stack before the caller releases the parser
object. The port covers fixed stacks, including the observed SQLite pushes
that stayed on the inline array. The driver owns tokenization, insertion of
a final semicolon where needed, and its own context and stopping rule.
[Pinned template](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/tool/lempar.c) ·
[Pinned tokenizer and driver](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/src/tokenize.c)

## Transferring an ET_REL contract to an executable

1. **Specify and prove the unit.** Pin a standalone parser object and its ABI,
   compilation flags and source contract. Annotate defined and undefined
   globals in `Unit.TU`. Prove the parser entry points as `FnSpec` contracts
   with a representation lemma connecting byte ownership and registers to
   the runtime memory relations. `TU.Sat` quantifies over placements,
   symbol valuations, relocated unit images and admissible extending
   contexts. Justify each relocated call and data address in `TU.image`.
   The available `tu_sat_of_code` shortcut requires an empty relocation
   list. [Unit](../../Silmaril/X86/Link/Unit/Defs.lean) ·
   [Contract](../../Silmaril/X86/Link/Contract/Defs.lean) ·
   [Function specs](../../Silmaril/X86/Link/FnSpec/Thms.lean)

2. **Discharge imported guarantees.** Use `AbiCompatible` to check unit ABI
   tags and `ImportsClosed` to supply a provider with a semantic refinement
   for each named import. Addressed table data need bytes, permissions and
   a frame in the parser precondition. The allocation and release function
   pointers arrive as caller arguments. Their guarantees must supply the
   callback ABI and include the paired release domain. Absolute symbols
   on the raw-link path also need the ABI policy's external checks and a
   safety proof at each resolved function address. [ABI](../../Silmaril/X86/Link/Abi/Defs.lean) ·
   [Composition at resolved addresses](../../Silmaril/X86/Link/Contract/Thms.lean)

3. **Validate each linked image.** Pin the actual inputs, selected archive
   members, link arguments, output hash, and a witness for placement, dropped
   sections, symbol resolution and entry. `validateN_sound` relates the
   actual bytes to a successful link and records coverage by a load segment
   with the required byte contents, zero fill and permissions. Composition
   needs equality between `prepare parsed W.dropped` and the objects in the
   stated units. Account explicitly for weak-symbol normalization, merge
   flags, dropped sections and their relocations. A changed preparation
   profile needs a bridge to the units used in composition.
   [Validation contract](../../Silmaril/X86/Link/Validate/Thms.lean) ·
   [Witness](../../Silmaril/X86/Link/Validate/Defs.lean)

4. **Establish loaded preconditions.** For closed imports, `validated_compose`
   yields safety at the linked address under `ImageLoaded`, with entry
   liveness, an aligned stack of sufficient budget and a framed `SysVPre`.
   Its conclusion is step-indexed partial correctness. Prove startup and
   callback preconditions separately. The public `ElfBind.code_loaded`
   theorem supplies code bytes given its symbol, placement, and loaded-image
   hypotheses. Connect that symbol and slice to the validated unit before
   using it. Dynamic relocation, GOT/PLT initialization and interposition
   require a loader argument for the actual call. The public dynamic ELF
   reader provides parsing facts at that boundary.
   [Loaded function specs](../../Silmaril/X86/Link/FnSpec/Thms.lean) ·
   [ELF symbol binding](../../Silmaril/Elf/Link/ElfBind/Thms.lean) ·
   [Dynamic ELF](../../Silmaril/Elf/Link/Dyn/Elf/Thms.lean)

A first artifact can use one fixed-depth grammar with an observable
destructor, one non-LTO parser object, and two small static ELFs placing
the exact object at different addresses. Include reachable successful and
failed outer allocation. Choose relocations supported by the validator.
For example, SQLite PIC references to `sqlite3CtypeMap` can use
`R_X86_64_REX_GOTPCRELX`, which requires separate treatment if it appears.
The public LibMini example demonstrates validation through a loaded
`FnSpec`. A Lemon representation lemma, relocation-parametric parser
proof, and the two certified links are future work. Inlining, LTO and
amalgamation can alter the API and object boundary, so establish the
contract against the resulting artifact. [Public LibMini example](../../Silmaril/Machine/Link/Examples/LibMiniClient/Thms.lean)
