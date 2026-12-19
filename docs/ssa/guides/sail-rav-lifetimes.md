# Two dynamic workers on Sail and RAV

**[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)** wrote
*ssa-v2*, its concurrent separation logic (CSL), the non-atomic RAV memory
machine and scheduler, and the verified single-cell program `prog1`.
This opt-in Silmaril extension connects his current program semantics and
Silmaril's [native contracts](native-run-contracts.md) to the checked Sail allocator.

The [serial worker extension](sail-serial-workers.md) proves the handoff
for any finite list of workers sharing one live byte.

In the two-worker program below the parent **reads and returns 1**.
Both machines preserve the passive frame. Sail spends two generations. RAV retains the final timestamps at both retired
addresses in the parent's view. The comparison works for **every** pair
of worker IDs fresh for the specified start and for **every** raw RAV
run on the specified ordered list of binders. At **each prefix** an actual RAV
execution exists with the indicated binders and endpoint exactly when
there is a paired path to that endpoint.

Import [`Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Thms`][thms].
The namespace is `Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime`.

## What runs

Silmaril's [earlier worker program][workers] adds a private lifetime
before Krishnaswami's handoff. The [designated program][program] has
the same worker prefix and uses his `prog1` under weakening. Its pending
nodes come from `SSA.RAGhostFree.target program`, the denotation after
ghost erasure. There is at most one live child at a time.

| Sail turns | Issuer and replies | RAV steps |
| --- | --- | --- |
| 1–5 | Main forks `i`. Child allocates `a` initialized to 2, frees it and finishes. Main joins `i`. | 1–4 |
| 6–10 | Main allocates `b` initialized to 0 and forks `j`. Child writes 1 and finishes. Main joins `j`. | 5–8 |
| 11–13 | Main reads `v` at `b`, frees it and finishes with `num v`. | 9–10 |

A fork supplies the ID to the parent and unit to the child. Join supplies
unit once the child has ended. Each finish acknowledges an ended tree
and leaves the RAV configuration unchanged. The ordered scheduler labels
are `[{i}, {a}, ∅, ∅, {b}, {j}, ∅, ∅, ∅, ∅]`. Only at exit are these
sets combined. `binder_union` computes the same set as
`LifetimeOwnership.path_binders`, including names of freed cells and
joined children.

## Hypotheses and observations

* `Handoff.Compatible (SSA.RAV.erase g) h a` and its counterpart for
  `b` require exact byte agreement, a valid allocator table, nominal
  freshness for the erased heap and room for each one-byte layout.
  Addresses are positive, fit in 64 bits and avoid existing live blocks.
* `Names (initial V g) a b i j` requires all four names to be distinct,
  nonzero and outside the full nominal support of the initial views and
  history. The reserve includes names in payloads and view coordinates.
  Freshness for the erased heap alone can miss these. With distinct,
  fresh addresses, `names_exist` supplies the IDs. Slot zero is main.
* `Checked` pairs a word of actual `LifetimeOwnership.Offer` transitions
  with `Execution Calls`. Each allocation runs `malloc64 1` and a
  private initializing store with no intervening turn. Loads, stores
  and free use the generation-checked ticket. The lifetime ledger checks
  retirement and masks free's backing tombstone. The allocator can reuse
  an address separately, but this continuous word cannot.
* `Observed` uses raw `SSA.RAV.RPoolStep (SSA.RAV.mach Nat)` transitions
  and a final `Done` test. It observes ordered binder sets, a typed
  `SSA.Val Nat` result and the whole final history. `Runs` additionally
  records issuers, the pending nodes, the replies and the final views.
  Sail alone checks the generations.
* [`Coupled`][defs] witnesses one sequence of offers, allocator calls,
  RAV requests and RAV replies. At every cut, including the two endpoints,
  the decoded allocator bytes agree with the erasure of the RAV history.
  The pools use different action signatures. Their correspondence is by
  the nodes and continuations taken on this word.

The native triple has its own entry condition. The owned history must
be current at the initial view and erase to a heap in
`RAGhostFree.entries P`. The logical input has empty tokens and the
obligation `Obs.obs ⊤ ∅`. The physical frame need only compose
with that history. The native post permits a fresh nominal representative.
The paired execution separately identifies the concrete binder sequence
and the concrete final frame.

## How the proofs connect

| Declaration | What it establishes |
| --- | --- |
| [`derived`, `native`, `triple_of_native`, `no_faults`][native] | The designated judgment has a derivation and a valid native contract in both modes. For a closed standard region with one ordinary exit, native partial safety suffices for the ghost-free RAV triple at any admissible start. The name type can be any infinite type with decidable equality. The initial owned part here is empty. No currency or safety premise is imposed on the passive frame or dispatcher. |
| [`returns`][thms] | Every actual RAV exit returns `num 1`, even without the binder sequence or Sail hypotheses. This uses the native postcondition and invariance of numbers under nominal renaming. |
| [`current`, `holds_spawn`, `holds_join`][laws], [`give_back`][thms] | A live byte has a separated part covering its timestamp and its **whole** publication. Fork copies the owner's view. Join takes the pointwise maximum. At the transfer join the same part is current for the child before and the parent after. For the corresponding Sail permission path, see [`Handoff.join_permission`][handoff]. |
| [`stale_after_write`][laws], [`waiting_read`][thms] | A direct read at the parent's view faults after the child's write, for every admissible stamp. This memory probe bypasses the pending join and cannot occur in the program. |
| [`runs_iff`, `replies_iff`][thms] | The reply is exactly 1. The final data are `initial ((V.set a p).set b w) g` for positive times `p, r, w` with `r < w`. Here `p` and `r` are the two allocation times. There is no cross-address order constraint. |
| [`project`, `exits`][laws], [`recover`, `observed_iff`][thms] | Matching requests and replies give actual steps. In reverse, the main thread waits while the child works. Only the scripted thread can step. Inverting the machine reply rules recovers a labeled run with the given pool, views and history. |
| [`checked_iff`, `spent`, `correspondence`][thms] | The existing Sail generator supplies offers. A permutation fixing the initial reserve and byte addresses moves the two child IDs to the requested pair. Deterministic checked calls force the load and allocator endpoint. The correspondence matches the reply with the RAV result and restores the passive history. Both generations are dead. |
| [`couple`, `Coupled.split`, `Coupled.forget`][laws] | For any finite word with Sail offers, matching RAV requests and successful RAV replies, initial byte agreement suffices to construct the checked calls and agreement at every cut. The proof inverts the machine results and uses the ledger to mask retired bytes. |
| [`checked_iff_coupled`, `raw_iff_coupled`, `prefix_iff_coupled`][thms] | In this program checked Sail lifts at the same reply and allocator endpoint. Conversely, each raw prefix with the indicated binders yields a paired path to the given RAV pool, views and memory. This requires neither a completed raw run nor a premise supplying the Sail offers. |
| [`backing_iff`, `drained_iff`][thms] | The existing worker certificate and byte agreement yield the permission invariant. For any finite word from this Sail entry the checked observation agrees with synchronized Sail RA and with buffered execution between drained FIFO endpoints. The same final ledger decodes the bytes. |

At allocation and free, the buffered model requires all buffers empty.
Other stores can remain pending between synchronization turns. Each
prefix comparison with FIFO uses a drained endpoint. It need not
preserve the flush choices of a longer run.

## Try a raw run

The first example recovers the typed RAV run. The second constructs
checked Sail calls from a raw prefix and the layout and freshness
hypotheses. Neither takes an ownership trace or a dispatcher as input.
Save both examples in one file named `Client.lean`.

```lean
module
import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Thms

open Silmaril.Machine.MemInterface.V2.Sail RAVLifetime
open Silmaril.X86.MemoryModel.Tso (Execution)

example {V : View} {g : History} {a b i j n : Nat} {τ : Pool (SSA.Val Nat)} {z : Data}
    (names : Names (initial V g) a b i j)
    (raw : Execution Step ((SSA.RAGhostFree.target program, SSA.RAV.Views.init V), g)
      [{i}, {a}, ∅, ∅, {b}, {j}, ∅, ∅, ∅, ∅] ((τ, z.views), z.mem)) :
    Runs (SSA.RAGhostFree.target program) (initial V g) (word a b n i j 1) τ z ∧
      τ.Done (.num 1) :=
  recover names raw

open LifetimeOwnership

example {V : View} {g : History} {a b i j : Nat} {h : Alloc.Heap}
    {es : List Event} {τ : Pool (SSA.Val Nat)} {z : Data}
    (ha : Handoff.Compatible (SSA.RAV.erase g) h a)
    (hb : Handoff.Compatible (SSA.RAV.erase g) h b)
    (names : Names (initial V g) a b i j)
    (pre : es <+: Workers.word a b h.table.next i j)
    (raw : Execution Step ((SSA.RAGhostFree.target program, SSA.RAV.Views.init V), g)
      (binders es) ((τ, z.views), z.mem)) :
    ∃ k, Checked g h es k ∧ SchedulerRA.agrees k.bytes (SSA.RAV.erase z.mem) := by
  obtain ⟨q, k, path⟩ := (prefix_iff_coupled ha hb names pre).1 raw
  obtain ⟨offers, calls, _, eq⟩ := path.forget
  exact ⟨k, ⟨q, offers, calls⟩, eq⟩
```

The [regressions][regression] exercise Sail RA, drained FIFO, an actual
RAV exit and independent timestamps. Byte 9 contains 42 and has
timestamp 5 while the initial view is zero. Addresses 8 and 10 are
allocated and retired, taking the counter from 7 to 9. Both spent
tickets fail their checks. `waiting_run` constructs the seven-step
RAV prefix after the child writes. `waiting_state` works on any such
prefix and recovers a ninth Sail turn, the child's finish, at the same
RAV endpoint. The stale load probe faults while the scheduler cannot
fault. Other tests exclude a false reply, address reuse and an
initially reserved view coordinate.

```sh
lake --wfail build +Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Regression
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env leanchecker --fresh Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Regression
```

## Boundaries and attribution

Offer generation and recovery concern this finite program and its ordered
binder sequence, including its prefixes. Other programs may have several
enabled actors or allocator choices that do not fit a Sail layout.
The earlier [mutex comparison][mutex] handles fixed threads
and locks and excludes allocation and free. The [lifetime comparison][workers]
already handles the older scheduler. The [open-pool comparison][open]
uses an environment, and the [ghost-free triples][erased] compare
nominal outcomes. Here the steps use the actual non-atomic scheduler
and retain the concrete names. The new designated worker prefix,
fresh-ID transport, operational proofs, native specialization and tests
are Silmaril additions. The original proofs and both earlier bridges
remain unchanged.

Krishnaswami's [original port](../../../NOTICES/KrishnaswamiSSA/README.md)
at `80df7eaef18731316a51ccf036a32b6eb662b033` supplies the older
`lean/SSA/Std/Example.lean`. His [RAV development](ssa-krishnaswami-dec16.md)
at `418a92e2115fbe42c3517ba368f32d789c8cb00f` supplies
`lean/SSA/RA/{Act,Cur,Sched}.lean`. His [designated example][example]
is from `lean/SSA/SC/Std/Example.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`. The
[current proof edition](../ssa-v2/krishnaswami-7f394f5c.md)
through `7f394f5c8c21de5007736dc2c4e6437b224cf017` supplies the run
soundness used here.

Sail and RAV clocks and retained messages are independent. The
correspondence concerns successful non-atomic single-byte operations.
It makes no claim about larger or overlapping accesses, exceptions,
atomic instructions, unrestricted dispatch, infinite executions,
fairness or hardware.

[defs]: ../../../Silmaril/Machine/MemInterface/V2/Sail/RAVLifetime/Defs.lean
[open]: ../../../Silmaril/SSA/RAVPool/README.md
[erased]: ../ssa-v2/comparisons/ra-ghost-free.md
[thms]: ../../../Silmaril/Machine/MemInterface/V2/Sail/RAVLifetime/Thms.lean
[program]: ../../../Silmaril/Machine/MemInterface/V2/Sail/RAVLifetime/Program.lean
[native]: ../../../Silmaril/Machine/MemInterface/V2/Sail/RAVLifetime/Native.lean
[laws]: ../../../Silmaril/Machine/MemInterface/V2/Sail/RAVLifetime/Laws.lean
[workers]: ../../../Silmaril/Machine/MemInterface/V2/Sail/LifetimeOwnership/README.md
[handoff]: ../../../Silmaril/Machine/MemInterface/V2/Sail/LifetimeOwnership/Handoff/Thms.lean
[mutex]: ../../../Silmaril/Machine/MemInterface/V2/Sail/RAVScheduler/README.md
[example]: ../../../Silmaril/SSA/KrishnaswamiRoTot/SC/Std/Example/Thms.lean
[regression]: ../../../Silmaril/Proofs/Machine/MemInterface/V2/Sail/RAVLifetime/Regression.lean
