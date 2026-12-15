# Nonrecursive mutexes on Sail V2

Import [Mutex.Thms](Thms.lean) for the public API and proofs, or
[Mutex.Defs](Defs.lean) for the models. The namespace is
`Silmaril.Machine.MemInterface.V2.Sail.Mutex`.

## Running a client

Use `Control.Program Mutex.interface T Q` with decidable equality on thread
IDs. Issue `.inl c` for an original x86 Sail request, or `.inr (.lock k)`
and `.inr (.unlock k)` for the two new requests. Each successful mutex call
returns unit and emits `.inr (issuer, op)`. For a model `M`, run
`P.run M.handle M.base.env`. For example, an RA observation has the form

```lean
Visible.Runs (P.run Mutex.ra.handle Mutex.ra.base.env)
  (q, Mutex.raInitial m) events (q', s)
```

All keys start free. A key is a natural number in a separate namespace from
the byte heap. A client can use the numeric address of a futex word as a
key. It must establish stable identity and account for aliases, address
spaces, lifetime and reuse when connecting keys to physical storage.

* A lock can succeed only when free and gives ownership to the issuer.
  Contention and recursive acquisition have no reply. Only the owner can
  unlock. An invalid unlock has no transition or error reply.
* Each transfer is one indivisible effect tick. With an interleaved client,
  keep a blocked thread at its pending request until it succeeds. The
  handler cannot suppress independent private transitions that the client
  itself allows there. Other threads and propagation may still step.
* There is no waiter queue, priority, scheduling order, fairness or
  eventual acquisition guarantee. All thread IDs are active. Stopping
  while holding a lock leaves it held. Completion is a client predicate.

## Memory and synchronization

The memory half uses [Control](../Control/Defs.lean) unchanged, including
the original reply types. Its successful observations are standalone reads
and writes of untagged byte spans and MFENCE. Atomic halves, RMW requests,
fetches and abort replies are outside this fragment. Mutex events have no
plain byte footprint. A plain store to address `k` cannot unlock key `k`.

| Model | Effect at successful lock and unlock | Final observation |
| --- | --- | --- |
| `sc` | Preserve the shared SC heap | `scFinal` compares heaps |
| `tso` | Require an empty **issuer** FIFO at each transfer | `tsoFinal` requires all FIFOs empty |
| `ra` | Lock joins the saved key view into the issuer. Unlock joins the issuer view into the key. | `raFinal` uses the latest modification timestamp at each byte |

Use `scInitial`, `tsoInitial` or `raInitial` with the initial partial heap.
On TSO, independent `XFlush` ticks can commit outstanding stores in FIFO
order before either transfer. No other buffer has to drain at that point.
This chooses a visible release point after prior stores have propagated.
On [RA](../RA.md), ordinary stores and loads already follow the backend's
release/acquire message rules. A mutex transfers the **whole** view through
[the existing synchronized RA machine](../RaceUB/RA/Defs.lean), without
changing byte history, the fence view or the memory instruction log.

## What the proofs give

* `ownership` projects a finite run to [RaceUB.Protocol](../RaceUB/Protocol/Defs.lean)
  with all issuers active. `lock_iff` and `unlock_iff` characterize its guards
  and updates. `exclusion` proves that the owner persists and no thread can
  acquire the key until that owner releases it.
* `Protected k x none events` requires every plain access covering byte `x`
  to be by the current owner of `k`. The publication theorems for SC, TSO
  and RA show that the entire word executes `ByteStep x`. Each load sees
  the last preceding store in issue order, or the initial byte. This
  applies independently to overlapping spans and arbitrary handoffs.
  At a TSO prefix `tsoByte` includes forwarding by the owner while held.
  It reads shared memory when free, or at a drained endpoint by
  `tsoFinal_byte`. Other bytes need no protection for this result.
* `scToTso` is a morphism of extended models. `of_sc` preserves the
  complete word, owners, control endpoints and heap with empty FIFOs.

### Race policies

For the downstream race-policy lift, use `sync`, `enabled` and the initial
and final functions above. Plain offers and private steps have no extra
gate. Only successful mutex events emit an edge. Unlock transfers
information from thread to key, lock from key to thread. Plain reads-from
and MFENCE supply no cross-thread edge to the [race monitor](../RaceUB.md).

`protected_hb` orders accesses made while holding the same key.
`protected_no_race` rules out a detector hit at an offered access when
every covered byte has a consistent protecting key throughout the prefix
and the issuer holds those keys. It needs no reply or drained endpoint.
It holds for both `.conflict` (read/write and write/write) and
`.writesOnly` (write/write only). Under the latter policy the chosen
backend still governs overlapping read/write behavior.

Whole-program UB admits arbitrary observations if **any** reachable clean
prefix can offer a first race. To apply the safety results to all accepted
observations, rule out faults across all such prefixes. Checking one
observed word cannot establish this. The concrete policy wrappers and
comparisons between their behaviors are separate from this API.

## Restriction and trace projection

`forget T` is the [Extension](../Extension/README.md) functor on relational
models. It keeps the state, memory handler, environment and simulation
map. `forget_extend` identifies its object with the framed original model.
`memory_only` uses the memory inclusion and the frame projection and lift
to recover exactly the original visible runs at any fixed lock state.
`forgetStep` and `forgetImpl` specialize the original V2 restriction
functors for total step models and monadic implementations. Blocking in
the models above is relational.

On **mixed** runs, `sc_erase` and `tso_erase` give forward projections to
control that guesses mutex replies. This can lose blocking constraints.
An RA acquire can change a thread's view without a memory instruction.
`ra_protocol` instead projects to synchronized RA, retaining the edges and
the per-key views. Erasing mutex events before race detection can turn an
ordered pair into a race.

## Target for a futex implementation

`Refines` requires every finite implementation fragment to project to an
abstract run with the projected control and state at both ends.
`refines_iff` reduces this obligation to each implementation tick.
The implementation LTS can restrict states to a proved reachable invariant.
Keep public memory events on the left. On the right, label successful
linearization points so that `emit` produces a lock or unlock, and map
internal retries, waits and wakes to the empty word. Preserve the client's
returned data. Prove initialization, correspondence of completed calls,
isolation of private lock words and synchronization of any atomic word
operations separately. [Futex wake](https://man7.org/linux/man-pages/man2/FUTEX_WAKE.2const.html)
alone carries no ownership or publication guarantee here.

This is a finite safety target. There is no implementation, liveness proof,
Linux refinement, pthread conformance result or glibc translation validation
in this development. For the related SSA work see Neel Krishnaswami,
[*ssa-v2*](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.

## Check

[Checks.lean](Checks.lean) constructs a typed RA handoff and excludes stale
overlapping reads under all three handlers. It also checks contention,
owner-only unlock, pending stores, race detection and restriction.

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.Mutex.Checks
```
