# Atomic lock words on Sail V2

A request observes and updates the same four bytes that a
[futex wait](../Futex/README.md) compares. The checked [lock fragment](WithFutex/Defs.lean)
has mutual exclusion on SC, FIFO TSO and release/acquire (RA). All three
admit a two-thread handoff with a blocking wait. These results concern a
Sail control graph. Verification of a pthread implementation and translation
validation against glibc remain open.

## API

Import `Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Thms`.
[Definitions](Defs.lean) and [theorems](Thms.lean) use the `AtomicWord`
namespace. A `Cmd` contains a `Futex.Addr`, an operation and a desired
`Futex.Word`. Its reply is always the old word.

| Operation | New word | Ordering in RA | Use in the fragment |
| --- | --- | --- | --- |
| `.cas expected` | Desired on equality, otherwise old | Acquire on equality, relaxed on mismatch | `fast a` tries 0 → 1 |
| `.exchangeAcquire` | Desired | Acquire | `contend a` sets 2 and enters only if the old word was 0 |
| `.exchangeRelease` | Desired | Release | `unlock a` sets 0 and requests a wake if the old word was 2 |

CAS is strong. The [shared address](../Futex/Word.lean) is aligned to four
bytes and its span fits in 64 bits. All bytes must be mapped. There is no
fault reply or partial update. `read_iff` and `read_put` prove the
little-endian encoding agrees with `Futex.readWord` for every 32-bit value.

## Linearization and visibility

Each request and reply occupy one effect tick of
[`Control.Program.run`](../Control/Defs.lean). `sc_iff`, `tso_iff` and
`ra_update` give `Update` on the shared heap. `Update.after` identifies
the next comparison, `put_frame` preserves every disjoint byte and
`Update.mismatch` preserves the heap. `fast_excludes` and
`unlock_contended` specialize consecutive updates of one word.

* **SC** uses the original [byte-machine](../../../../../X86/MemoryModel/Tso/Defs.lean)
  `SCStep.rmw`. The heap changes immediately.
* **TSO** uses `XStep.rmw` on committed memory. The issuer must first
  drain its FIFO, even on mismatch. Schedule `XFlush` ticks as needed.
  The atomic tick preserves all buffers. `tso_visible` gives the issuer's
  post-step view of the entire shared heap. Ordinary Sail requests retain
  their original weak steps and forwarding. A later flush by another
  thread can change the heap.
* **RA** uses the original [message history and views](../RA.md).
  `coherent` requires a single latest timestamp on the word and bounds
  the thread and source views there. Success allocates one fresh timestamp
  later than that source. Acquire imports the predecessor's release view.
  Release publishes the writer's view. Every successful RMW carries the
  predecessor's publication forward. A mismatch advances only the
  observer's word view. Each operation appends one RMW record, stamped by
  the new modification or by the source on mismatch. SC and TSO write
  back the same bits on mismatch. RA creates no modification in this case.

`ra_handoff` transfers lower bounds from release to the next acquire.
`ra_carries` preserves a publication through intervening RMWs on the word.
`ra_load_visible` checks the next ordinary Sail load after an adjacent
release and acquire. For a disjoint payload whose latest timestamps were
known to the releaser, the load must return the pre-release bytes.
`ready_initial` and `ra_possible` give existence for repeated mapped
one-word operations. They make no scheduling or fairness guarantee.

## Restriction and blocking

`scModel`, `tsoModel` and `raModel` add the atomic handler to the actual
Sail handlers. [`Extension`](../Extension/README.md) supplies the categories.
`forget` maps models and simulations to their memory part. `forget_sc`,
`forget_tso` and `forget_ra` recover the original handlers and environments
on the original states. `scToTso` is an arrow with state map `xembed`.
`forgetStep` and `forgetImpl` restrict total step models and monadic
implementations along the memory inclusion. The scheduling models are relational.

Import [`AtomicWord.WithFutex.Thms`](WithFutex/Thms.lean) for both APIs.
`WithFutex.extend` uses `Futex.extend` with a single table of waiters.
`run` also gates private steps. Pending and selected callers must resume
before issuing other requests. Wake and resume transmit no memory view
and grant no ownership. `unlock_before_wait` excludes registration on 2
if the released zero is still current. `pending_after` identifies the value
checked when registration succeeds.

`WithFutex.forget` keeps the joint state. `project` drops the slots and
`lift` initializes them to idle. `memory_visible` proves equality of
behaviors at idle slots for embedded memory-only programs, up to event tags.
Erasing updates from mixed executions changes the question.
`sc_cannot_erase` exhibits a run whose final heap no empty SC event word
can reproduce.

## Scope of the lock results

`WithFutex.sc_exclusive`, `tso_exclusive` and `ra_exclusive` cover every
finite prefix of interleaved copies of `fragment` on one key. At most one
thread is at `.held`. All threads start at `.start` with idle slots.
TSO starts drained and RA starts at timestamp zero. The fragment issues
no ordinary loads or stores. Its three `*_handoff` witnesses start from
a mapped zero and end with the second thread holding 2 after a woken retry.
Spurious resumes and mismatches also lead to retry. No progress, starvation
freedom, or invariant for arbitrary critical sections follows.

For race policies, reserve the word for atomic updates and futex
comparisons. Exclude overlapping plain accesses, pending plain writes,
address reuse and collisions with other synchronization keys. These are
client obligations outside the fragment. Ordinary events have tag `.inl`.
The extra atomic event retains `thread`, `cmd` and `old`. On this reserved
word, `cmd.acquires old` and `cmd.releases` identify synchronization
directions. Failed CAS and futex events have no such edge. Atomic events
have no plain footprint. For the combined model use `Futex.enabled` for
plain offers and `Futex.scFinal`, `tsoFinal` or `raFinal` for observation.
The TSO test requires drainage. Race UB and mixed write/write policies
are separate from the defined executions proved here.

## Instruction example and references

[`Instruction.typed`, `eval_iff` and `fast_free`](Instruction/Thms.lean)
connect a LambdaSSA instruction with a 64-bit address operand and 32-bit
result to the Sail handler. `cir_result` checks its update against
[`Cir.RmwOp.result`](../../../../../X86/Concurrency/Cir/Defs.lean).
The [Sail block bridge](../BlockBridge/README.md) describes the relation
to Neel Krishnaswami's *ssa-v2* (`80df7eaef18731316a51ccf036a32b6eb662b033`).

The three-state protocol follows the normal low-level lock pattern in
[glibc 2.39](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/sysdeps/nptl/lowlevellock.h)
and its [wait loop](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/nptl/lowlevellock.c).
The graph abstracts away the initial relaxed check in the slow path,
syscall errors, robust and priority-inheritance locks and platform code.
The instruction example covers one operation. No full SSA lowering,
Linux refinement, C/C++ memory model or binary equivalence is asserted.

## Check

[Checks.lean](Checks.lean) also exercises a byte hole, FIFO drainage and
a payload that becomes visible after acquire.

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Checks
```
