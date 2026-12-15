# Waiting on a shared word in Sail

A futex lets a thread sleep if a word still has the value it expected.
The comparison and registration have one serialization point. Wake selects
registered waiters. A caller that returns must check its condition again.
Neither operation changes the word or transfers ownership of a lock.

Import [Futex.Thms](Thms.lean) for the API and its safety theorems. Names
below are relative to `Silmaril.Machine.MemInterface.V2.Sail.Futex`. Build
the [two-thread schedules](Checks.lean) and their proof dependencies from
the repository root with the pinned toolchain.

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.Futex.Checks
```

## Calls and scheduling

[Word](Word.lean) can be imported on its own. `Addr.val` is a four-byte
aligned byte address with the entire span below 2⁶⁴. `readWord` takes
four little-endian bytes from a single snapshot and returns a `BitVec 32`.
A missing byte disables wait. Wake uses only the key.

[Defs](Defs.lean) defines the typed commands, observations and `Step`.
Each thread has one slot. Initially every slot is idle.

| Command | Reply | Slot transition |
| --- | --- | --- |
| `wait a x`, word differs | `.mismatch` | Idle throughout. The call ends with a comparison error. |
| `wait a x`, word equals `x` | `.pending` | Idle → pending on `a` in the comparison tick. The call is still outstanding. |
| `wake a n` | Number selected | The caller is idle. Distinct pending callers on `a` become selected. |
| `resume` | `()` | Selected → idle after wake, or pending → idle spuriously. |

Pending and resume are internal to a blocking wait. The scheduler records
the cause in the resume event. The caller receives no proof that the
condition holds. The wake policy fills the bound or exhausts eligible
waiters. It specifies no FIFO or priority order. A zero bound selects
nobody. A wake on an empty queue leaves no credit for future callers.

[Models](Models.lean) builds on [Sail Control](../Control/Defs.lean).
`extend M shared` gates ordinary requests with `enabled t s`. Use
`run M shared P` to gate private ticks as well. While pending or selected,
the caller can issue only resume. Use `Program.interleave` or equivalent
local control to prevent other callers from changing its program counter.
Independent propagation remains enabled. An unfair schedule can leave a
call outstanding forever. Completion is a separate predicate on endpoints.

## No lost wake

There are two cases in the serial order on one key.

* **Wake first.** If the published word still differs at the later
  comparison, `wait_after_change` proves mismatch with no registration.
  Publication must be visible and an intervening change back to the
  expected value must be ruled out.
* **Wait first.** `wait_eq` proves immediate registration. In
  `no_lost_wake`, any finite sequence of ticks may intervene provided
  the waiter has not resumed. At wake, a finite set covering everyone
  still pending on this key must fit within the bound. The caller is then
  selected, even if an earlier wake already selected it. `selected_persists`
  keeps the selection until resume. `wake_one` handles a sole pending
  waiter and a positive bound.

`wake_possible` needs no finite thread type. `wake_count` identifies the
exact set newly selected. With more waiters than the bound, a particular
caller can be missed. Selection alone guarantees no eventual return.

## Visibility and races

| Instance | Original handler and environment | Shared snapshot | Final-memory test |
| --- | --- | --- | --- |
| `sc T` | `Control.sc`, `Control.noEnv` | SC memory | `scFinal` compares the heap. |
| `tso T` | `Control.tso`, `XFlush` | Committed `XState.memory` | `tsoFinal` also requires drained FIFOs. |
| `ra T` | `RA.handler`, `RA.noEnv` | `RA.finalMem` at the latest timestamp of each byte | `raFinal` compares that heap. |

`extra_preserves_memory` covers the full underlying state. Wake performs
no implicit fence or flush. A TSO writer may see a buffered update via
forwarding while the wait comparison still sees the old word. Under
[RA](../RA.md), the comparison does not import a release view. A retry
must use the synchronization required by the client protocol.

For the [Sail race policies](../RaceUB.md), keep the full schedule and
use `enabled` for racing plain offers too. Map each futex event to no
plain access and no synchronization edge. Apply the conflict or
write/write policy to ordinary memory events as usual. The initial and
final tests in `Models` support each policy on each handler. A fault
prefix need not be drained. These safety theorems apply to defined runs
and make no assertion about arbitrary outcomes admitted after UB.

A lock refinement must reserve the whole word, exclude overlapping plain
accesses and linearize its atomic updates against the same snapshot.
Alignment alone cannot ensure that four RA bytes came from one store.
The ordinary stores in the examples illustrate visibility. They supply
no atomic compare-exchange, release/acquire lock protocol, or proof that
plain payload accesses are race-free.

## Forgetting and projection

`forget I T E` specializes the [Extension](../Extension/README.md)
functor to the futex vocabulary. It keeps the joint state and environment
and maps a simulation to its memory component. `scToTso` gives a concrete
arrow using empty FIFOs and immediate propagation. `forgetStep I` and
`forgetImpl I` target the existing deterministic and monadic categories.
The blocking handlers themselves are relational.

* `project` drops the slots. `embed` inserts idle slots and
  `embed_project` proves their composite on the original model is the
  identity. `forget_visible` gives exact agreement from idle slots.
* `memory_image` characterizes **all** finite visible executions of a
  memory-only program translated by `Program.map (Extension.inl I interface)`.
  All slots stay idle and every event is a tagged original event.
* `erase_visible` projects a **mixed** execution to `Extension.hide P`.
  It deletes futex events and projects both endpoints. Hidden control
  guesses replies, so this implication goes only one way.

## Refinement boundary

The Linux [futex](https://man7.org/linux/man-pages/man2/futex.2.html),
[WAIT](https://man7.org/linux/man-pages/man2/FUTEX_WAIT.2const.html) and
[WAKE](https://man7.org/linux/man-pages/man2/FUTEX_WAKE.2const.html)
contracts motivate this subset. A Linux adapter must justify a stable
common key and shared snapshot, the eligible set at each positive wake,
and the serialization of comparison with queue insertion. It translates
mismatch to `EAGAIN`, reports the wake count and accounts for interruption
or spurious return. The core has no syscall encoding, timeouts, requeue,
priority inheritance or address aliasing.

Neel Krishnaswami authored *SSA v2* and *The concurrent calculus*
(commit `80df7eaef18731316a51ccf036a32b6eb662b033`). This futex
specification and its proofs are Silmaril work. Verification of a
futex-based SSA lock and translation validation against glibc remain
separate tasks.
