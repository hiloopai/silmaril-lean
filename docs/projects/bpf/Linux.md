# Linux v6.18 eBPF bytecode extensions

[Linux.Defs](../../../Silmaril/Machine/BPF/Linux/Defs.lean) exports a pure
interpreter and a [wire codec](../../../Silmaril/Machine/BPF/Linux/Wire.lean)
under `Silmaril.Machine.BPF.Linux`. It adds the following single-slot
instructions to the [ISA](ISA.md) Linux profile. The existing ISA and
[Extended](Extended.md) entry points keep their original behavior.

| `Extra` | Opcode | `dst`, `src` | `off` | `imm` |
| --- | --- | --- | --- | --- |
| `acquire` | W `c3`, H `cb`, B `d3`, DW `db` | result, address base | signed displacement | `0x100` |
| `release` | same | address base, value | signed displacement | `0x110` |
| `cast .toArena` | `bf` | result, value | 1 | 1 |
| `cast .toUser` | `bf` | result, value | 1 | `0x10000` |
| `mayGoto` | `e5` | 0, 0 | signed displacement | 0 |

Opcode bytes are hexadecimal. [RFC 9669 §§3–5][rfc] supplies the base layout
and instruction families. The new tags come from Linux's [UAPI][uapi],
[cast selector][selector] and [operand conventions][operands]. The UAPI
comment mentions `goto_or_nop`, but the enumeration and [conditional jump
check][jcond] define only `BPF_MAY_GOTO`. Other subtypes are rejected.

## Integration

* `Insn H K` wraps an ISA instruction in `.base` or an `Extra` in `.extra`.
  `embed` preserves the original slots and external identifiers.
* `fromBytes endian features bytes` returns `Option (List Concrete)`.
  It tries the existing `.linux618` decoder first, including its kfunc index
  convention. Extra instructions must re-encode exactly and use R0–R10.
  `features.atomics` gates both new memory operations. Casts and pseudo
  jumps are available even with `Features.disabled`. Use the existing ISA
  decoder for a profile without extensions.
* `run cfg platform program driver fuel state budget` uses Extended states,
  external replies and fuel units. `runBytes cfg platform features bytes
  driver fuel state budget` decodes the whole stream first, even at zero
  fuel. Start with `Extended.initial` and `{}` for the budget. To resume
  after exhaustion, pass the returned state and budget, and advance the
  driver by the fuel used.
* `Outcome.result` is `.ok` with the Extended result or `.error (why, state)`
  with `.encoding`, `.missingArena` or `.needsLong64`. The last two checks
  apply only when executed. VM faults, including writes to R10, are
  `.ok (.stop (.fault …) state)`. A failed check preserves its pre-state.
  `Outcome.budget` remains observable in every case. The AST entry point
  skips structural and feature checks.

## Platform contracts

**Acquire and release.** The [interpreter][access] and [operand checks][checks]
distinguish loads from stores at all four widths. Execution uses one
naturally aligned Extended load or register store, even when ordinary
accesses permit unaligned addresses. Loads require readable bytes and
zero-extend. Stores require writable bytes and truncate. Byte order,
effective address wrap and span checks follow Extended. `Platform.long64`
defaults to true and gates DW only. This is a single-threaded, sequentially
consistent abstraction without interference, memory barriers, ordering
events or a weak-memory correctness claim.

**Casts.** `Platform.arena` defaults to absent. Supply an `Arena` with the
upper 32 bits of the user mapping base (`userHi`) and the
[`BPF_F_NO_USER_CONV`][flag] setting. AS1 → AS0 keeps the low 32 bits and
clears the high half. AS0 → AS1 joins `userHi` to the low half, unless the
low half is zero or conversion is disabled, in which case the high half
is zero. This follows the [cast checks][cast], [rewrite][rewrite] and
[x86-64 conversion][x86]. It models pointer bits only. It neither allocates
an [arena][arena] nor adds a kernel mapping base on a subsequent memory
access. Pointer provenance, valid ranges and correspondence between the
supplied memory and a real mapping are external assumptions.

**Pseudo jumps.** The [non-timed rewrite][jump] uses one hidden counter
shared by all sites in a frame. Each [invocation][init] starts with
[`BPF_MAX_LOOPS`][limit] (8,388,608). A positive count decrements and falls
through. At zero, the branch goes to PC + 1 + signed offset and stays at
zero. The model treats offset zero as a no-op, following [no-op removal][nop]
on the [privileged path][priv]. It still charges one VM step and keeps the
original slot numbering. It does not simulate instruction rewriting or
cascading jump adjustments. Bad targets fault on the next fetch.
`Budget.saved` mirrors the caller stack, innermost first. For a supplied
mid-run state, keep these depths equal and supply the counters for those
invocations.

These contracts combine selectable machine assumptions. They do not
describe a particular kernel configuration. The [x86-64 JIT][timer]
supports a [timed rewrite][timed], which this model omits. There is no
termination guarantee, verifier verdict, internal opcode support, JIT
equivalence proof or live kernel execution.

## Checked properties

[Linux.Thms](../../../Silmaril/Machine/BPF/Linux/Thms.lean) exports the proofs.

* `fromBytes_iff` characterizes successful decoding by structural validity
  and exact encoding in either byte order. `decode_iff` and
  `decodeProgram_iff` do the same for slots. `base_rejects_extra` proves
  disjointness from both base profiles.
* `run_embed` preserves the entire Extended result, including state, faults
  and exhaustion, for all drivers, initial states, budgets and fuel.
  `runBytes_base` extends this to bytes accepted by either base profile.
  `runBytes_encode` preserves mixed execution including the budget.
* `acquire_eq` and `release_eq` identify the aligned transitions.
  `cast_roundtrip` holds for zero-extended arena values. `branch_count`
  counts visits with nonzero offsets in one frame using saturating
  subtraction. `restore_caller` restores the counter across a call.

[Tests](../../../Silmaril/Machine/BPF/Linux/Tests.lean) checks handwritten
bytes in both orders, a mixed program, the Linux arena page example,
memory permissions, malformed fields, platform rejection, loop fuel,
wide continuation targets and nested calls. Build and replay with the
repository toolchain.

```sh
lake build --wfail +Silmaril.Machine.BPF.Linux.Tests
lake env leanchecker --fresh Silmaril.Machine.BPF.Linux.Tests
```

Linux references pin v6.18 at `7d0a66e4bb9081d75c82ec4957c50034cb0ea449`.
[RFC 9669 text][text] SHA-256
`54f2d19798d73937befd63ebf7fa65f1a2f1d4a5be29404fb641ca73bb8a1469`.

[rfc]: https://www.rfc-editor.org/rfc/rfc9669.html
[text]: https://www.rfc-editor.org/rfc/rfc9669.txt
[uapi]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h#L22-L59
[selector]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h#L1365-L1367
[operands]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/filter.h#L360-L381
[jcond]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L16705-L16727
[access]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/core.c#L2201-L2235
[checks]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L7859-L7926
[flag]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h#L1432
[cast]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L15671-L15716
[rewrite]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L22043-L22052
[x86]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/arch/x86/net/bpf_jit_comp.c#L1732-L1761
[arena]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/arena.c#L12-L38
[jump]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L22325-L22336
[init]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L22866-L22899
[limit]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/bpf.h#L2109-L2110
[nop]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L21060-L21086
[priv]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L24671-L24681
[timed]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L22282-L22324
[timer]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/arch/x86/net/bpf_jit_comp.c#L4029-L4032
