# Release/acquire on the Sail memory interface

For finite runs from empty store buffers, **SC ⊆ TSO ⊆ RA** on the same
Sail control graph. The comparison preserves the visible instruction word
and both control endpoints. It also preserves the entire final partial
memory when the TSO buffers are drained.

**Neel Krishnaswami** authored *SSA v2* and *The concurrent calculus*,
commit `80df7eaef18731316a51ccf036a32b6eb662b033`. The concurrent
calculus uses explicit lock, fork and join operations. The byte RA handler,
FIFO simulation and litmus proofs here are new Silmaril work. They give
a memory interpretation to any client of the existing Sail control API.
They make no correction to Krishnaswami's calculus and assert no equivalence
between acquiring a lock and reading a release message.

## Applying the results

Import [RA.Thms](RA/Thms.lean). Names below are relative to
`Silmaril.Machine.MemInterface.V2.Sail`.

| Declaration | Use |
| --- | --- |
| [`Visible.of_sc`](Visible/Thms.lean) | Existing embedding of an SC run in TSO with empty buffers at both ends. |
| `RA.of_tso`, `RA.of_sc` | Obtain `RA.Runs P q q' m es u` with the same instruction word and drained heap. The second composes the two embeddings. |
| `RA.of_tso_prefix` | Keep the word and residual control even with pending stores. Obtain a finite sequence of additional flushes to a drained state whose memory agrees with RA. |
| `RA.tso_execution` | Apply the simulation to the independent x86 byte machine. Exclude RMW events explicitly. Sail schedules already exclude them. |
| `RA.visible_iff`, `RA.runs_iff` | Recover a run of `P.schedule` and an `Execution RA.Step`. The first keeps both RA states. The second starts at `RA.initial m` and projects with `RA.finalMem`. |
| [`RA.tso_subset`, `RA.sc_subset`](RA/Outcomes/Thms.lean) | Compare complete shared WHILE outcomes for any common word-and-heap filter and projection. `RA.noFence_complete` relates the restricted handler to syntax inclusion. |

The [handler](RA/Defs.lean) answers `Control.Program.run` using
[`Control.Observes`](Control/Defs.lean) and the independent `RA.Step`
relation. Control chooses a command and receives its actual typed reply.
`RA.factors` separates control from memory at every tick. The
[WHILE backends](RA/Outcomes/Defs.lean) therefore also support
[`Observation.handler_eq_machine`](Observation/Thms.lean).

The inclusion hides private control steps and propagation. It keeps the
*global* order of instructions, thread identifiers, addresses, returned and
written bytes, and MFENCE. Skip is required only by the complete WHILE
observations. The thread type needs decidable equality and may be infinite.
The prefix theorem is existential. It implies neither fairness nor
eventual drainage on a given infinite schedule. There is no comparison of
infinite behaviours, exact ticks, caches or internal memory states.

## When can a byte be read?

* Timestamp 0 holds the given initial partial memory. A store chooses a
  fresh positive number strictly beyond the writer's view on each byte
  it covers. It records one message with that footprint and the writer's
  updated view. For overlapping writes the numbers give modification order.
  Issue order can differ. `latest` takes the maximum separately at each
  address, and `finalMem` reads at those maxima.
* A load picks a timestamp for each requested byte. The selected messages
  must already exist and supply the reply. The thread imports **all**
  their release views by pointwise maximum with its own view. On each
  read byte, the selected stamp must be at least that maximum and at
  most `latest`. The new view records the selected stamps there and
  retains the imported bounds everywhere else. This prevents observing
  a publication while ignoring the writes it carries.
* MFENCE joins the issuing thread's view with a shared fence view and
  writes the result to both. Thus later fences inherit earlier fences
  in visible order. Other threads need an acquire or a fence to import
  that information.

Every ordinary store and load receives release and acquire semantics,
respectively. This synchronization differs from ordinary **plain** memory
with a race detector that orders threads only through explicit primitives.
A read's source stamp is evidence of data flow. Whether it creates a
happens-before edge for a race test depends on that test's synchronization
rules. The handler adds no lock, spawn or join events. Private control
steps, including WHILE fork and join, never exchange memory views.

### Width, atomicity and errors

`Control.Observes` accepts successful standalone RW requests with zero tag
bits and any byte count, including zero, and MFENCE. The descriptor's
standalone predicate checks RW and absence of the atomic-operation flag.
Instruction fetch, locked operations, RMWs, LFENCE, SFENCE, exception
replies and capability tags have no transition. Base addresses come from
64-bit requests. Span arithmetic uses natural numbers without wraparound.
Stores can map previously absent bytes. A read with an absent source byte
is disabled.

A write has one stamp for its entire span. A load can combine sources
from overlapping stores. Importing all sources before testing the bounds
matters even inside a single load. TSO flushes whole spans and forwards
per byte. There is no assumption of aligned or disjoint accesses, fixed
width, total initialization or a unique writer. These rules specify a
mixed-size byte model. They do not assert hardware atomicity, the C/C++
rules for overlapping atomics, or equivalence to a graph with indivisible
read units.

## Proof and witnesses

[Numbering](../../../../Proofs/Machine/MemInterface/V2/Sail/RA/Clock.lean)
traverses the finite execution backwards. Undoing a flush restores a
numbered FIFO head. Undoing an enqueue recovers that store's number from
the tail. Equal addresses and equal data never identify occurrences.

[Replay](../../../../Proofs/Machine/MemInterface/V2/Sail/RA/Simulation.lean)
goes forwards. The last flushed stamps describe shared memory. Overlaying
a thread's FIFO stamps describes its forwarded bytes and bounds both its
view and every view carried by a source it can read. A flush changes the
simulation invariant without taking an RA step. An empty issuing FIFO at
MFENCE keeps the shared fence view bounded by the flushed stamps. Drainage
makes all overlays agree with the shared stamps. The
[Sail proof](../../../../Proofs/Machine/MemInterface/V2/Sail/RA/Inclusion.lean)
uses the existing visible-run characterization and proves finite drainage
from finite support.

The RA state retains a chronological trace. `trace_events` erases the
annotations to recover the word. `unique_stores` and `load_origin`
identify each source as initialization or a unique earlier store with
matching data. `load_sources` exposes the imported lower bounds.
`view_mono`, `latest_mono`, `load_latest`, `store_latest` and the three
frame lemmas support replay on a single heap when the thread knows the
latest stamps on the accessed footprint.

### Interleaving other requests

[RA.Simulation.Thms](RA/Simulation/Thms.lean) exposes the numbering and
matching relations. `Back` chooses a later clock and reconstructs a
numbering from any fitting endpoint plan. `Move` then replays an RA step
from any matching earlier state. `ordinary`, `flushes` and `compose`
handle instructions and propagation. `fit_exists` supplies the last
plan even when some finite queues remain. `empty_thread` bounds the
issuer’s view by the shared front, `clear_byte` gives exact heap agreement
where no FIFO covers that byte, and `install` handles an immediate shared
write with separate bounds on the issuer and publication views.

## Litmus tests and related models

[RA.Litmus.Thms](RA/Litmus/Thms.lean) checks the following distinctions.

| Test | Result |
| --- | --- |
| Shared WHILE store buffering | `sb_strict` reuses the [existing separation](StoreBuffering/Thms.lean). RA admits both zero replies and SC excludes them. |
| Two independent readers | `new_then_old_allowed` and `new_then_old_forbidden` separate RA from TSO for a fixed interleaving of actual Sail requests. Reordering the readers changes the observation. |
| One pending write | `undrained_counterexample` refutes preservation of TSO's unflushed shared heap, even for one byte. |
| Publication and ordered fences | `publication_forbidden` and `fenced_stale_forbidden` exclude stale replies for every assignment of stamps. |
| Partial forwarding | `mixed_forwarding` reads two different sources in one instruction with reversed modification and issue orders on the overlapping byte. |

The [x86 lattice](../../../../X86/MemoryModel/Lattice/Thms.lean) proves
`tso_le_ra` for graph candidates. Its RA predicate ignores fences.
[OpAx](../../../../X86/MemoryModel/OpAx/Thms.lean) explains why partial
forwarding complicates comparison with indivisible units. The present
proof starts directly from `XWeakStep` and covers partial forwarding.

For the release-view construction, see Yotam Dvir, Ohad Kammar and
Ori Lahav, [*A Brookes-Style Denotational Semantics for Release/Acquire
Concurrency*](https://doi.org/10.1145/3715096), and the library's
[coverage guide](../../../../Semantics/BrookesRA/Coverage.md).
That development uses rational intervals, RMWs and fork/join views.
This finite instruction semantics uses natural-number stamps, byte
footprints and an ordered fence view. It does not claim adequacy for
the Brookes denotation or the whole SSA calculus.

## Checking

From the repository root with its pinned toolchain, run

```sh
root=Silmaril.Machine.MemInterface.V2.Sail.RA.Litmus.Thms
lake build --wfail "+$root"
make check CHECK_TARGETS="+$root"
lake env leanchecker --fresh "$root"
```
