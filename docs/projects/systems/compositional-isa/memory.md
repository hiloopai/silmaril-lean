# Memory requests, effects and execution

**Design proposal.** Keep register storage local to an instruction. Let it
issue typed requests to a memory handler, then continue using each reply.
A scheduler chooses when threads and the handler can step. From these
executions we can derive ordered traces and sets of possible effects. The
register-only [architecture guide](arch-fragments.md) covers none of these
memory executions.

## One thread with reads, writes and FAIL

Start with [`MemInterface.Interface`][interface]. For a command `c : I.Cmd`,
the type of its answer is `I.Reply c`. The existing [`FreeI I A`][free]
has two forms, `ret a` and `request c k`, where `k` chooses the rest of the
computation from the reply. Use it for finite instruction executions. A
[deterministic handler][step] takes a state and command and returns a reply
and successor state. A relational handler can allow several such pairs.

For a first experiment, use a partial byte map and the following policy.

- A read returns the mapped byte. A write replaces a mapped byte and returns
  unit. Either access to a hole returns an abort and leaves memory unchanged.
- Represent `FAIL reason` as a terminal result in `A`. An abort is a reply
  that the instruction can handle or convert to `FAIL`. Stop sequencing on
  `FAIL` and retain the handler state and log. There is no implicit rollback.
- A blocked request waits for another transition to enable it. An unsupported
  command lies outside the chosen signature. An impossible path has no run.
  Give undefined behavior (UB) a separate outcome and refinement policy.
  An empty transition relation alone cannot distinguish these cases.

For example, read `x` yielding 7, write 7 to `y`, then read a hole `z` and
convert the abort to `FAIL`. The log contains all three command/reply pairs.
The successful read and write survive, and `y` still holds 7. A return type
that discards the log and state on error would lose this prefix.

### Exact erasure and effect sets

Instrument the **same** handler `H` by appending each command and reply to
a log in its state. With `erase` dropping only the log, the proposed law is

```text
erase (run loggedH program (memory, [])) = run H program memory
```

The one-step projection preserves replies, so both runs choose the same
continuations, including on abort. This is an application to prove using
[`Supported.run_translate`][supported] with the identity interface map.
For register instructions, take `A` to be the local register outcome and
embed `localStep` using `ret`. Prove that putting back the registers on
success recovers `Arch.sem`, with faults unchanged, empty log and untouched
memory. In the [extended RV64 machine][rv-ext], even a load into `x0` can
fault. Discarding the destination write does not make that step request-free.

Project the log to sets of locations successfully read and written. In the
example these are `{x}` and `{y}`. Record the failed attempt and terminal
separately. Concatenation becomes componentwise union. Joining over admitted
runs and their prefixes gives **may** effects, including effects before
failure or during divergence. [Region effect envelopes][effects] support
such bounds and distinguish reachable halts. Sets forget order, multiplicity,
read values and dependencies. They cannot determine which executions are
possible.

[Maurer input and output regions][maurer] describe semantic dependence and
possible changes on admissible states. Writing a byte back unchanged still
produces a write event even if the transformation is the identity. To compare
the two descriptions, prove a frame or dependence bound for a total
interpretation and account for the post-state reply cell separately.

## Shared memory under SC and x86-TSO

For **sequential consistency (SC)**, interleave commands in one total order
respecting each thread's program order. A successful ordinary load sees the
latest preceding write to each byte, or its initial value. For **x86 total
store order (TSO)**, the [byte model][tso] enqueues stores in a FIFO per
thread. Each loaded byte comes from the newest covering entry of that
thread, falling back to shared memory. A flush drains the oldest entry.
`MFENCE` and locked read-modify-write require the issuing buffer to be empty.
A weak step permits finite flushes around the visible event.

### Why the final heap is insufficient

Start with distinct mapped bytes `x = y = 0` and empty buffers.

| Thread 0 | Thread 1 |
| --- | --- |
| Write 1 to `x` | Write 1 to `y` |
| Read `y` into `r0` | Read `x` into `r1` |

SC excludes `r0 = r1 = 0`. Each read would have to precede the other
thread's write, making a cycle with program order. TSO can buffer both
writes, perform both reads and then drain. Both models can end with
`x = y = 1` and identical read/write sets. The load replies distinguish
them. Inserting `MFENCE` after **each** store excludes the two-zero outcome.
The [litmus theorems][tso-laws] include the word-model SC prohibition and
the byte-model `sb_allowed` and `sb_mfence_forbidden`.

### Scope of the comparison

The [x86 V2 handlers][bridge] accept standalone data reads and writes of
`n` bytes with zero tags, plus `MFENCE`. Read holes give an abort. Writes
succeed even to previously unmapped bytes. Fetches, atomic halves, tagged
accesses, `LFENCE` and `SFENCE` have no handler step. The underlying byte
model flushes whole spans atomically, even across cache lines, and uses
unbounded addresses. Hardware tearing, wraparound and fairness are outside
that model.

- **One thread to SC.** First restrict to mapped ordinary RAM, identical
  widths, byte order and permissions, and no interference. Prove equality
  of replies and final memory under matching failure rules. The write-hole
  policy above differs from the bridge. For a single TSO thread starting
  with an empty buffer, relate SC memory to the thread's buffered read
  view. Require a final drain before comparing shared heaps.
- **SC to TSO.** [`sc_to_tso_handler`][bridge-laws] embeds one SC command
  with the same reply and empty buffers at both endpoints.
  [`of_sc_x`][tso-laws] embeds finite SC memory-event executions.
  To lift this to programs, relate thread states and continuations, match
  initial memory and terminal outcomes, and show the scheduler admits the
  necessary flushes. The target inclusion is SC behaviors ⊆ TSO behaviors
  after hiding flushes. Store buffering rules out the converse in general.

A [block](blocks-and-regions.md) must allow scheduling at every cut the
instruction model admits, including between requests of one instruction
when permitted. Coalescing a path into one atomic step can remove runs.
Splitting a locked operation can add runs. Preserve the cuts and atomic
groups or prove equivalence under an explicit restriction on interference.

## Lowering a supported part of Sail

The repository's [V2 signature][v2] follows Sail's [reads][read],
[writes][write] and [barriers][barrier]. Configuration fixes address width
and space, access descriptor, abort type and barrier kind. Each access
indexes its own byte and capability-tag counts. Reads return bytes and tags
or an abort, writes return unit or an abort, and barriers return unit.
The barrier's ordering constraint belongs to the handler.

For each Sail model, select a supported command predicate. Map commands
forward and dependent replies back. Check address and length constraints,
byte order, tags, access classification, abort handling and fence ordering.
Prove that the target handler projects to the source handler on this
signature. [`Supported.translate`][supported] covers finite trees with
one target request per source request and a total reply map.
[Partial][partial] and [relational][relational] adapters distinguish an
unmapped request from a mapped request with no adapted reply. They describe
individual exchanges. Multi-step lowering needs a path simulation with
explicit atomicity and scheduling rules.

- [Tiny x86][tiny] uses tag-free little-endian accesses and exits on an
  error. Its three fence kinds exceed the bridge's supported subset.
- The pinned [Sail RISC-V physical interface][riscv] uses distinct read and
  write records, metadata and reserved/conditional accesses. Its write
  wrapper returns false on error, while the read wrapper exits. The
  [fence instructions][rv-fences] distinguish predecessor and successor
  sets. Start with plain accesses. RISC-V's weak memory ordering model
  (RVWMO) needs a separate adequacy proof.
- General Sail can expose [address announcements][announce], exclusive
  accesses, nondeterministic choices and other outcomes. For example, the
  [V2 write contract][write] discards an impossible exclusive path. Preserve
  observable outcomes or exclude them explicitly. Tag counts alone supply
  no capability semantics.

The existing [Sail memory dialect][dialect] proves typing and sequential
evaluation laws for byte loads, byte stores and fences. Its `MemOp.run`
returns `none` for malformed operands or aborts. The [request interpreter][interp]
retains the reply and successor state even on abort. Use that level for
logging, and prove the projection to the coarser dialect separately.
Concurrent adequacy and general Sail translation remain open.

[interface]: ../../../../Silmaril/Machine/MemInterface/Defs.lean
[free]: ../../../../Silmaril/Machine/MemInterface/V2/Free/Defs.lean
[step]: ../../../../Silmaril/Machine/MemInterface/V2/StepCat/Defs.lean
[rv-ext]: ../../../../Silmaril/Machine/RiscV/Ext/Machine/Defs.lean
[supported]: ../../../../Silmaril/Machine/MemInterface/Supported/Thms.lean
[partial]: ../../../../Silmaril/Machine/MemInterface/Partial/Thms.lean
[relational]: ../../../../Silmaril/Machine/MemInterface/Relational/Thms.lean
[effects]: ../../../../Silmaril/Semantics/Region/Effects/Defs.lean
[maurer]: ../../../maurer-machines.md#admissible-memory
[tso]: ../../../../Silmaril/X86/MemoryModel/Tso/Defs.lean
[tso-laws]: ../../../../Silmaril/X86/MemoryModel/Tso/Thms.lean
[bridge]: ../../../../Silmaril/Machine/MemInterface/V2/X86/Bridge/Defs.lean
[bridge-laws]: ../../../../Silmaril/Machine/MemInterface/V2/X86/Bridge/Thms.lean
[v2]: ../../../../Silmaril/Machine/MemInterface/V2/Defs.lean
[dialect]: ../../../../Silmaril/Machine/MemInterface/V2/Sail/Thms.lean
[interp]: ../../../../Silmaril/Machine/MemInterface/V2/Sail/Interp.lean
[read]: https://github.com/rems-project/sail/blob/e9e7eb3180b84176272905fc5afa00f7efdd901d/lib/concurrency_interface/read_write_v2.sail#L90-L145
[write]: https://github.com/rems-project/sail/blob/e9e7eb3180b84176272905fc5afa00f7efdd901d/lib/concurrency_interface/read_write_v2.sail#L205-L227
[barrier]: https://github.com/rems-project/sail/blob/e9e7eb3180b84176272905fc5afa00f7efdd901d/lib/concurrency_interface/barrier.sail#L54-L59
[announce]: https://github.com/rems-project/sail/blob/e9e7eb3180b84176272905fc5afa00f7efdd901d/lib/concurrency_interface/read_write_v2.sail#L278-L301
[tiny]: https://github.com/rems-project/sail-tiny-x86/blob/229bd8448937042baa51b0a2d14bc437929b0dce/interface.sail#L111-L152
[riscv]: https://github.com/riscv/sail-riscv/blob/27224ccb2290f022e46213c05b3e72e8a9ea635e/model/core/phys_mem_interface.sail#L73-L149
[rv-fences]: https://github.com/riscv/sail-riscv/blob/27224ccb2290f022e46213c05b3e72e8a9ea635e/model/extensions/I/base_insts.sail#L441-L512
