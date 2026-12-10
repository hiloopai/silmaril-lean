# Memory requests, effects and execution

**Checked for finite request executions.** [Logged][logged] instruments a
total deterministic handler and separately defines a one-request transition
for interleaving. [Byte][byte] uses the existing Sail V2 x86 commands for
mapped byte RAM. [The bridge laws][byte-laws] compare individual byte
accesses with SC and lift finite SC request schedules to x86-TSO.
[Resumable regions][region-laws] compare certified block routing with
instruction dispatch at every request cut. [Independent x86-TSO
steps][independent-laws] allow a store to flush even after a fault.
Run the [byte][checks] and [region][region-checks] regressions with

```sh
lake build --wfail +Silmaril.Machine.MemInterface.Logged.Byte.Checks \
  +Silmaril.Machine.MemInterface.Logged.Regions.Checks
```

## Execution boundaries

For [`I : Interface`][interface], each command `c : I.Cmd` has its own
reply type `I.Reply c`. [`FreeI I A`][free] has two forms, `ret a` and
`request c k`. A reply `r` selects the residual computation `k r`.
The runners here use commands and replies in `Type`.

| API | State and step | Run boundary |
| --- | --- | --- |
| [`StepModel I`][step] | `H.step s c : I.Reply c × H.State` | [`Supported.run`][supported] follows one tree to `ret` and returns the result and state. |
| [`V2.Sail.MemStep cfg S`][interp] | `step c s : V2.Reply cfg c × S` | `FreeI.interp` in `StateM S` retains the successor even on abort. The checks apply erasure with `H := ⟨S, fun s c => step c s⟩`. |
| [`Interleaving.Handler I Tid S`][logged] | `H t c s r s' : Prop` | `Step H` advances one thread by one reply. [`Trace.Runs`][runs] can end at any finite prefix. |
| [`scHandler` / `xTsoHandler`][bridge] | x86 V2 relations on `Mem` / `XState Tid` | Successful TSO events may include finite silent flushes. A read abort leaves the state unchanged. |
| [`Regions.X86.Independent`][independent] | `WithSilent issue XFlush` on pending trees and `XState Tid` | A request issues without flushing. Each FIFO drain is a separate silent step. |

## One thread with reads, writes and FAIL

`Byte.ram` selects 64-bit addresses, canonical ordinary read and write
descriptors, one byte and zero tags. `Byte.mapped` uses the existing
`Mem := Nat → Option (BitVec 8)`. A read returns the mapped byte. A
write replaces it and returns unit. Either access to a hole replies
`.error ()` without changing memory.

- An abort is a reply. A client can recover. `load` and `store` turn it
  into FAIL with the access and address as reason.
- `Outcome E A := UB (Except E A)` distinguishes success, FAIL and UB.
  [`run_andThen`][logged-laws] resumes only on success, preserving the
  reached state and log on either stop. This is a thread-local rule.
  Connecting UB to a [prefix-preserving refinement policy][ub] is open.
- A blocked request is still pending. `Interleaving.Blocked` requires an
  explicit waiting policy and no handler reply in the current state.
  A returned outcome cannot be blocked. Another thread may enable the
  request later. There is no progress guarantee. Unsupported commands
  lie outside the selected signature and impossible paths have no witness.
  The total sequential handler cannot block.

The [checked program][checks] reads 7 at address 0, stores 7 at address 1,
then reads a hole at 2. It returns FAIL for the read at 2. The log contains
all three exchanges in order, including the abort. Address 1 still holds 7.
A suffix store of 99 never executes. Separate checks cover an aborted store,
recovery from an abort, a same-value store and a UB stop. A test-only
waiting policy blocks a read until another thread changes the byte.

### Exact erasure and effect sets

`Exchange I := Sigma I.Reply` pairs each command with its typed reply.
The reference handler `instrument H` appends exchanges in order. Repeated
list append takes quadratic time in the trace length. [`run_erase`][logged-laws]
proves, for any initial log `xs`,

```text
Prod.map id Prod.fst (run (instrument H) p (s, xs)) = run H p s
```

The projection is a `StepHom`. [`Supported.run_translate`][supported]
with the identity map gives identical return values and final handler states,
even for reply-dependent commands. `run_prefix` gives the final log as
`xs` followed by the log produced starting at `s` with an empty log.

`effects Byte.observe` collects successful locations tagged by direction.
The checked set is exactly `{Access.read 0, Access.write 1}`. Failed attempts
remain in the trace. `effects_append` turns concatenation into union and
`effects_prefix` preserves earlier observations even on later failure.
The sets forget order, multiplicity, values and dependencies. The handler
and the pending computations determine which paths are possible.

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

**Checked at the command boundary.** [`Byte.read_sc`][byte-laws] shows
that SC admits the reply and successor of `Byte.read`, including a hole
abort. `Byte.write_sc_iff` proves the same for `Byte.write` exactly when
the byte is mapped.

**Checked for finite interleavings.** `Interleaving.Step` keeps all pending
trees and one shared handler state. It replaces just `ps t = request c k`
with `k r` and emits `(t, ⟨c, r⟩)`. [`runs_map`][logged-laws] lifts a
reply-preserving state map through every finite path. Applying
[`sc_to_tso_handler`][bridge-laws] gives
[`Interleaving.sc_to_tso`][byte-laws] on the full x86 interface for paths
admitted by SC. It preserves the exact thread-labelled trace and residual
trees, with `xembed` supplying empty buffers at the endpoints. The
[regression][checks] interleaves a store between two reads of the same
byte. The reader sees 0 then 7 under both handlers. [`of_sc_x`][tso-laws]
is the separate inclusion for byte memory-event executions.

**Independent flushes.** [`Regions.X86.issue`][independent] uses one
`XStep` on success, with the same supported commands and hole-abort rule
as `xTsoHandler`. `Independent` adds a choice of one `XFlush` at any
cut. It emits no exchange and leaves every tree alone. `Weak` adds the
same choice to `Step xTsoHandler`.

- [`X86.runs_iff`][independent-laws] equates finite paths of `Independent`
  and `Weak` for the same ordered exchanges, pending trees, shared memory
  and buffers at both endpoints. Initial and final buffers are arbitrary.
  A successful weak request expands into finite flushes, one reply and
  finite flushes. A hole abort itself has no flushes. Independent flushes
  on **both** sides account for empty traces and drains after a return.
- `X86.of_sc` composes the existing SC lift with this expansion. All
  buffers are empty at the compared SC cuts via `xembed`. An intermediate
  store can be buffered until a separate flush. This is a one-way
  inclusion. In a general TSO path a successful store exchange records
  issue, and the byte may still be absent from shared memory at return.

**Next steps for SC and TSO.**

1. Relate complete single-thread `Byte.mapped` runs to SC paths after
   `Supported.translate` along `inclusion ordinary`. Require mapped
   stores at each reached state and prove the converse by uniqueness of
   SC replies and successors on this subset.
2. For a single TSO thread starting with empty buffers, compare the
   buffered read view with SC throughout arbitrary flush schedules and the
   shared heap after a final drain. No result here forces a drain.

## Memory along blocks and regions

A **region of code** selects instruction starts and routes block entries.
It grants no permissions over data addresses. Two regions may access the
same byte. Address ownership would require a separate permission policy
and frame laws covering stores and delayed flushes.

### Certificate and comparison

[`Regions.Program`][region-defs] supplies a fixed decoded image, concrete
PC, label, address arithmetic and a `FreeI` tree per instruction.
The return value is the [block path outcome][paths], either a new local
state or a tagged fault, stop or unsupported result. The shared handler
state stays outside the tree. A request-free instruction can return
directly. `resume` attaches the next computation only on success.

`Program.isa` instantiates the existing [path semantics][paths] with
`Branch`, the ordered exchanges and result along any typed reply branch.
This overapproximates the replies of any particular handler. Certifying
just the replies seen in an isolated run would miss interference.

For each thread, `Entries.id` selects a `RegionId`. Its region routes
entry labels to block IDs in the `BlockId` source table. The tree builders
require decidable support. `Entries.Certified` requires all of the following.

1. The initial local state is admitted.
2. [`ISA.Wired`][paths] checks each admitted block. All source starts
   are in support. At every reached instruction the label, decoded
   opcode and positive length agree. Normal interior successors satisfy
   concrete fallthrough. Normal internal block transfers renew admission
   and strictly lower the entry rank. These checks cover **all** reply
   branches, including branches infeasible under a given handler.
3. Each block selected at an admitted entry has at most `width`
   instructions.

[`Program.routed_eq`][region-laws] compares two trees. Routing spends
one unit of fuel per block. Dispatch uses only the actual PC and image
and tests support per instruction. For block fuel `n > rank(entry)` and
instruction fuel `m ≥ n * width`, the trees are equal even with different
cutoff policies. Both check for exit before checking fuel. `Entries`
chooses `n = rank(entry) + 1` and `m = n * width`. `Program.link_eq`
allows a new region or other suffix at a normal exit if both continuations
agree on every such first exit. Terminals skip the suffix.

### Scheduler cuts and effects

[`Entries.runs_iff`][region-laws] compares **all finite prefixes** with
the same scheduler and initial shared state. Equality of the initial
trees lets the very same `Trace.Runs` witness serve on both sides,
including every intermediate configuration. Use `Interleaving.Step H`
for one request and reply, or `WithSilent H silent` to allow independent
handler steps. Neither instruction retirement nor block transfer creates
an atomic scheduler step. The handler can be partial or nondeterministic.

At any cut, [`Trace.Runs.append`][runs] joins paths with identical
residual trees for **all** threads and identical handler state, including
TSO buffers. `Entries.effects_iff` gives equal possible effect sets at
each fixed cut for any observer of thread-labelled exchanges.
`effects_append` gives union across the cut. A silent flush changes no
exchange-based effect set.

When a thread returns, `Entries.completed_step` or `Entries.completed`
projects its ordered `localLog` to [`ISA.regions`][paths], even if other
threads are still pending. [`ISA.regions_iff`][path-laws] then gives a
first exit under PC dispatch. This projection is one-way. A local path
by itself supplies no shared-state witness for the replies.

### Two threads and a fault

The [checked reader and writer][region-checks] start at different PCs.
Bytes 1 and 2 initially hold zero. Byte 3 is a hole.

| Order | Thread and block | Exchange |
| --- | --- | --- |
| 1 | Reader, copy | First read of byte 1 returns 0. |
| 2 | Writer, writer | Store 7 to byte 1, then return. |
| 3 | Reader, copy | Second read **of the same instruction** returns 7. |
| 4 | Reader, copy | Save 7 to byte 2. |
| 5 | Reader, check | Read byte 3, receive an abort and fault at PC 2. |

The SC prefix ends after exchange 2 with the second read pending.
Both programs admit the same suffix. The fault retains both register
values, the earlier writes and the aborted exchange. The overwrite of
byte 2 with 99 never issues. The successful effect set is exactly
`{read 1, write 1, write 2}`.

An independent TSO path has the same trace with the save still buffered
after the fault. The reader's view of byte 2 is 7, the writer's view and
shared memory still give 0, and the reader cannot issue an immediate
`MFENCE`. One flush after both returns yields the SC heap and empty
buffers without changing the trace.

**Limits.** The comparison assumes the supplied instruction trees and
fixed image. Byte decoding, ISA-specific retirement, locked groups,
cyclic regions, progress, fairness, UB refinement and [effect envelopes
for divergence][effects] need separate arguments. See the
[block and region guide](blocks-and-regions.md) for adapter obligations.
For a request-free fragment, prove agreement with
[`Arch.sem`](arch-fragments.md) and that it leaves shared state alone.
In [extended RV64][rv-ext], even a load into `x0` can fault.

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
individual exchanges. [PartialGraph][partial-graph] embeds partial adapters
into relational ones. Multi-step lowering needs a path simulation with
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

**Next steps for Sail.** The existing [Sail memory dialect][dialect] proves
typing and sequential evaluation laws for byte loads, byte stores and
fences. `MemBlock.toRegion_eval_iff` covers one normal exit at label 0.
First prove that projecting the logged request interpreter to successful
results recovers `MemOp.run`, which returns `none` for malformed operands
or aborts. Then extend the proof to `MemBlock` and a supported source
model. Keep failure prefixes in the richer semantics. Concurrent adequacy
and general Sail translation remain open.

[logged]: ../../../../Silmaril/Machine/MemInterface/Logged/Defs.lean
[logged-laws]: ../../../../Silmaril/Machine/MemInterface/Logged/Thms.lean
[byte]: ../../../../Silmaril/Machine/MemInterface/Logged/Byte/Defs.lean
[byte-laws]: ../../../../Silmaril/Machine/MemInterface/Logged/Byte/Thms.lean
[checks]: ../../../../Silmaril/Machine/MemInterface/Logged/Byte/Checks.lean
[region-defs]: ../../../../Silmaril/Machine/MemInterface/Logged/Regions/Defs.lean
[region-laws]: ../../../../Silmaril/Machine/MemInterface/Logged/Regions/Thms.lean
[region-checks]: ../../../../Silmaril/Machine/MemInterface/Logged/Regions/Checks.lean
[independent]: ../../../../Silmaril/Machine/MemInterface/Logged/Regions/X86/Defs.lean
[independent-laws]: ../../../../Silmaril/Machine/MemInterface/Logged/Regions/X86/Thms.lean
[paths]: ../../../../Silmaril/Machine/Block/Paths/Defs.lean
[path-laws]: ../../../../Silmaril/Machine/Block/Paths/Thms.lean
[runs]: ../../../../Silmaril/Machine/Trace.lean
[ub]: ../../../../Silmaril/Machine/UBTrace/Thms.lean
[partial-graph]: ../../../../Silmaril/Machine/MemInterface/PartialGraph/Thms.lean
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
