# Standard-frame leaf certificates

Unoptimized GCC and Clang builds wrap a leaf body in the frame-pointer
prologue and epilogue:

| Bytes | Instruction |
| --- | --- |
| `55` | `push rbp` |
| `48 89 E5` | `mov rbp, rsp` |
| … | body |
| `5D` | `pop rbp` |
| `C3` | `ret` |

`Silmaril.X86.FramedLeaf.check` accepts exactly this shape around a body of
`PureLeaf.RegisterOp` operations, under the forms and CMP rule of
[register mode](sqlite-pure-translation.md#register-mode). The prologue stores
RBP below the entry stack pointer, so these functions are not register-only,
and the topic sits beside `Silmaril.X86.PureLeaf` rather than inside it.
[Definitions](../../Silmaril/X86/FramedLeaf/Defs.lean) ·
[Contract](../../Silmaril/X86/FramedLeaf/Contract/Defs.lean) ·
[Theorems](../../Silmaril/X86/FramedLeaf/Thms.lean) ·
[SQLite tests](../../Silmaril/X86/FramedLeaf/Tests.lean)

## Contract

The premises are `PureLeaf.EntryMapped` and `PureLeaf.CallReady`, plus
`FrameReady` for the **frame slot**, the eight bytes below the entry RSP. The
slot must be readable and writable, and apart from the function bytes so that
the push cannot change an instruction fetched later.

`check_sound` gives `Correct f ops`: an `AccessReturn` trace on `X86.Ext` that
lists the data accesses of every step before the first return. The push stores
the slot, the `mov` and the body operations access no data, the pop loads the
slot, and the return loads the return word. The final state is
`finish m exit (evalRegisterOps ops (enter m.core))`:

- the body's register and flag effects, computed from `enter`, where RSP and
  RBP both hold the slot address;
- RBP restored, RSP past the return word and RIP at the exit;
- memory `savedMemory m`, where the slot still holds the caller's RBP.

| Theorem | Statement |
| --- | --- |
| `check_relates` | Acceptance relates the whole decoded suffix to the prologue, the operations and the epilogue |
| `check_sound` | Acceptance gives `Correct` |
| `Correct.result` | `ResultCorrect`: the call returns, writes only the slot, restores RBP and has the given i32 result |
| `AccessReturn.returns` | An access trace is an `Ext.Returns` run |
| `AccessReturn.ofFirstReturn` | A `PureLeaf.FirstReturn` trace is an access trace with no access before the return |

The theorems use only `propext`, `Classical.choice` and `Quot.sound`.

## SQLite example

The tests take `sqlite3_threadsafe` and `sqlite3_libversion_number` from the
SQLite 3.54.1 default x86-64 `-O0` corpus variant, at the link-time addresses
pinned in `Silmaril.Elf.Corpus.SqliteBuildQueries.Equivalence`. Both bodies are
one `mov eax, imm32`. `threadsafeO0_result` and `versionO0_result` state that
every call returns 1 and 3054001. The register-only checker rejects the same
bytes. The standard-frame checker rejects a frame-free body and a wrong
immediate.

```sh
lake build --wfail +Silmaril.X86.FramedLeaf.Tests
```

## Pinned spill bodies

GCC `-O0` also stores each argument in the frame after the prologue and
reloads it at every use. A leaf makes no call, so these slots stay below RSP,
in the red zone. `Silmaril.X86.FramedLeaf.Spill` pins three such bodies from
the same `-O0` shared object byte for byte, as
[`BufferLeaf`](sqlite-buffer-leaves.md) pins its `-O2` recipes. The checker
is byte equality with the pinned encoding.

| Rule | SQLite function | Bytes | Frame | Effect |
| --- | --- | ---: | ---: | --- |
| `get4` | `sqlite3Get4byte` | 24 | 32 | Returns the big-endian value of the four bytes at RDI |
| `put4` | `sqlite3Put4byte` | 31 | 36 | Writes ESI big endian to the four bytes at RDI |
| `setlkTimeout` | `sqlite3_setlk_timeout` | 34 | 24 | Returns 25 when ESI is below -1 as a signed value, else 0 |

The frame is the span below the entry RSP that the body writes: the saved RBP
and the spill slots. `FrameReady` requires it to be readable, writable and
apart from the body. `Correct rule entry` takes the loaded bytes, the
`BufferLeaf.Entry` state and `FrameReady`, and gives a
`BufferLeaf.ReturnsWithAccesses` trace that lists the data access of every
step. At the return, RBP is restored, RSP is past the return word and RIP is
at the exit. Memory changes only in the frame and, for `put4`, the four
destination bytes.

- `get4` requires the four buffer bytes to be readable and apart from the
  frame, and sets RAX to their big-endian value.
- `put4` requires the destination to be writable and apart from the frame, the
  return slot and the body. RAX holds RDI and RDX the swapped ESI.
- `setlkTimeout` makes the same accesses on both branches and leaves the flags
  of `cmp dword [rbp-12], -1`. The result is SQLite's with `SETLK_TIMEOUT` and
  `API_ARMOR` disabled: `SQLITE_RANGE` below -1, else `SQLITE_OK`.

| Theorem | Statement |
| --- | --- |
| `get4_correct`, `put4_correct`, `setlkTimeout_correct` | Each rule meets `Correct` at every entry |
| `correct` | Every rule meets `Correct` at every entry |
| `check_iff` | A rule accepts exactly its pinned bytes |

The tests match each rule to the host reader's slice of the gcc `-O0`
inventory and reject the other slices and the `-O2` get recipe.
[Definitions](../../Silmaril/X86/FramedLeaf/Spill/Defs.lean) ·
[Theorems](../../Silmaril/X86/FramedLeaf/Spill/Thms.lean) ·
[Inventory tests](../../Silmaril/X86/FramedLeaf/Spill/Tests.lean)

```sh
lake build --wfail +Silmaril.X86.FramedLeaf.Spill.Tests
```

## Scope

The checker requires the exact prologue, epilogue and body forms above, with
a complete canonical decode and no trailing instruction. It rejects `leave`,
stack adjustments, argument or local spills such as `mov [rbp-4], edi`, any
other data access, branches and calls. Body operations that read RSP or RBP
see the slot address. The spill rules cover only their three pinned
encodings, not spill layouts in general. The
[leaf bundle](sqlite-leaf-bundle.md#framed--o0-bodies) accepts framed register
bodies and each spill rule under its signature. Its Lean checks translate all
four gcc `-O0` rows. The `sqlite-pure-propose` producer emits neither form,
and the replayed bundle fixture still abstains on those rows.
