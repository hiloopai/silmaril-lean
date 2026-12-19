# Matching disjoint worker stores on Sail and RAV

**[Neel Krishnaswami][notice]** wrote *SSA-v2*, its concurrent separation
logic (CSL), the typed thread calculi and the non-atomic RAV scheduler.
This independent Silmaril extension of the [serial comparison][serial]
allows multiple workers to be runnable at the same time.

Every finite interleaving of the listed stores that preserves each
worker's local order is possible. Given a Sail execution and a RAV
execution of that interleaving, the proof pairs **every original state
of both executions**. Given just one, it constructs the other. Two
closed typed programs illustrate the rule with overlapping allocations
and forks. The designated program never faults on RAV and returns 2 whenever
it exits. The legacy program transfers ownership for the Sail
memory comparison.

Choose an import under
`Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving`.

| Header | Scope |
| --- | --- |
| [`Thms`][api] | Arbitrary finite interleavings of disjoint stores |
| [`ExampleThms`][example] | The two closed programs and their operational comparison |
| [`Contracts`][contracts] | Both CSL derivations, raw fault and exit guarantees, and RA and FIFO comparisons |

## What is observed

In the [definitions][defs], `Trace` records a label and the complete
successor state for each real step, including the final state.
`record` and `Trace.execution` relate this to the existing finite
`Execution`. An empty path records no successors.

| Observation | What is given |
| --- | --- |
| `CheckedStep` | A worker, payload and ticket. The actual legacy node issues an offer, the Sail protocol and ledger admit it, and the checked allocator call succeeds. Each state includes the control, ledger and allocator heap. |
| `RawStep` | An actual RAV scheduler step with empty binder. The shared history and the proposed worker's view change. The requested byte appears in the erased successor heap. Each state includes the pool, all views and the entire history. |
| `Delta` | An actual RAV step with its binder set and a change of history. No worker, payload or order is supplied. |
| `Paired` | The existing lifetime coupling for a single store, with byte agreement at both cuts. |

Empty binders cannot distinguish workers. In the [checked
counterexample][regression], the same cut admits two first stores with
empty binders. Worker 20 can write at timestamp 14 on byte 8. Worker
21 can write at timestamp 9 on byte 9. The second successor cannot
be the first worker's step. Comparing only the union, or even the
ordered list of binders, loses this distinction.

Worker identity also matters at forks. In the [serial counterexample][reuse],
RAV can reuse 20 after a join and terminate with ordered binders
`[{8}, {20}, ∅, ∅, {20}, ∅, ∅, ∅, ∅]`. No continuous Sail offer path
has that list. `Relay.admits_iff_distinct` characterizes the precise
obstruction for the serial program under its freshness and layout
hypotheses. Here the two IDs are distinct throughout.

The [inversion proof][store] uses the original scheduler constructors.
A history change rules out thread and lock operations. A view change
identifies the issuer of the remaining base action. Its pending node
determines the argument and continuation. Even a store of an unchanged
byte advances the timestamp.

## Reusing the rule

`Workers` assigns injective nonzero child IDs and pairwise distinct
byte addresses. `Ready` checks the two pending store prefixes, active
Sail slots, live generation-checked tickets with representable 64-bit
addresses, an allocator heap obtained from its ledger, and agreement
on erased bytes. Each worker must cover its own byte's publication.
Other bytes may be stale. The prefix can end in arbitrary code.

A label in the schedule is a worker index and a byte. For each worker
`i`, `shuffle_iff` says that its initial list equals `stream i ps`
followed by the remaining list. Thus the same [induction][trace]
applies at the empty cut, at intermediate cuts and at the end.

| Declaration | Guarantee |
| --- | --- |
| `realize`, `at_clock` | Every legal finite shuffle runs. A paired store at a positive clock is possible exactly when that clock exceeds the issuer's current coordinate. |
| `zip_trace`, `project_trace` | The two projections equal both supplied lists of states, with no choice of replacement clocks or intermediate configurations. |
| `raw_iff`, `checked_iff` | A given trajectory on either side of a legal shuffle is equivalent to a paired one preserving it. |
| `changing_iff` | Under `Closed`, infer a legal schedule from any sequence of consecutive history-changing RAV steps, preserving all raw states. |
| `checked_recover` | Under `Ends`, infer legality from successful stores using the worker tickets, even when the proposed payloads are untrusted. |
| `resulting`, `frame`, `outside` | Each worker retains currency of its final payload. The pending parent, join modes, residual code and all unregistered history entries survive. |

`Closed` requires every possible base node to belong to a listed
prefix and its immediate continuation after the prefix to have no
base node. Synchronization nodes can be pending. `Delta` excludes
taking their steps during the comparison. `Ends` requires each
legacy continuation to have no immediate store to its listed address.
Neither premise assumes a dispatcher is safe or a control path exists.

## Two overlapping workers

The two [sorted terms][terms] contain no literal addresses or child
IDs. `TwoWorkers.enter` generates a common cut from their actual
entries with empty history and zero starting view. One legal choice
allocates 8 and 9 at generations 0 and 1 and RAV timestamps 1 and 1.
It then forks 20 and 21. `overlap` proves both children are enabled
and main is waiting to join 20.

Worker 20 stores 1 and then 2 at 8. Worker 21 stores 3 at 9. Its
store may occur before, between or after the other two. The [exit
proof][exit] acknowledges both finishes, joins 20 then 21, reads 2
at 8, frees 9 then 8 and acknowledges main's return. Finishes
stutter on RAV. The ledger spends exactly two generations. The
allocator has no bytes or live tickets left and the RAV history is
empty. The final views are computed from the **given** store endpoint
by the two joins.

`TwoWorkers.bridge` and `interleaved` cover every complete shuffle
on that cut. `prefixes` and `checked_prefix` recover the order at
partial cuts without a premise about completion. `three` shows that
any three consecutive RAV history changes at this cut exhaust the
stores and admit the specified cleanup. The [regressions][regression]
reject reversed local order and the wrong byte.

## What the CSL derivations add

The [judgments][statements] use the same typed terms as `enter`.
Both start with an observation of rank ⊤ and no obligations or owned
bytes. The parent gives each worker a different cell and an observation
of rank zero. It retains the first handle across the second fork
and the second handle across the first join. After the joins, the
read establishes the value of the return binder. Freeing the cells
does not discard that fact.

Each calculus derives its own judgment in both `.part` and `.tot`
modes with the equation-effect restriction. The whole program has
effect `Fx.none`. In particular, there is no nonblocking flag.

| Declaration in `TwoWorkers` | Quantifiers and conclusion |
| --- | --- |
| [`DesignatedCode.native`][current] | Safety and effects hold in the mathematical native SC run model. |
| `DesignatedCode.no_faults`, `DesignatedCode.returns` | From any initial history and view, the erased program cannot fault on RAV. Every raw exit returns 2, regardless of binder choices and scheduling. |
| [`LegacyCode.certified`][legacy] | The legacy term has the ownership certificate on every initial heap. |
| `LegacyCode.memory_models` | Fix any finite offer path from the legacy pool entry and backing memory whose ledger-visible bytes agree with the initial heap. For each proposed final allocator heap, checked calls exist if and only if synchronized Sail RA reaches it. The same equivalence holds for drained FIFO. |
| `backings` | Every coupled prefix from the example's empty entries admits both backing runs with the same word and ledger-visible end heap. |

The raw guarantees use the partial native contract with the entire
initial history as a passive frame. They do not assert progress or
termination for arbitrary RAV schedules. The backing comparisons
preserve the offer path and mask retired bytes through its final
ledger. FIFO requires drained endpoints and drained inputs to
allocation and free. Flush choices can differ between prefixes.

In [`Regression.all_models`][regression] the middle shuffle yields
an actual raw RAV exit and both backing runs. To check an individual
execution and the schedule-independent result, save this as
`Client.lean`.

```lean
module
import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Contracts

open Silmaril.Machine.MemInterface.V2.Sail RAVLifetime Interleaving TwoWorkers
open Silmaril.X86.MemoryModel.Tso (Execution)

theorem run_between :
    ∃ τ z, Execution Step (config (SSA.RAGhostFree.target DesignatedCode.program) blank)
      (binders (word [(false, 1), (true, 3), (false, 2)])) (config τ z) ∧
      τ.Done (.num 2) ∧ z.mem = SSA.FMap.empty := by
  have ok : Full [(false, 1), (true, 3), (false, 2)] := by unfold Full; decide
  obtain ⟨_, τ, z, path, _, ret, mem⟩ := interleaved ok
  exact ⟨τ, z, project path.forget.2.2.1, ret, mem⟩

theorem no_other_result {W : View} {g m : History} {B : Finset Nat} {v : SSA.Val Nat}
    (exit : SSA.RAV.RPoolExits (SSA.RAV.mach Nat)
      (SSA.RAGhostFree.target DesignatedCode.program, SSA.RAV.Views.init W) g B v m) :
    v = .num 2 :=
  DesignatedCode.returns exit
```

```sh
lake --wfail build +Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Regression
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
```

## Scope and provenance

The general rule starts at a cut where each worker is about to run
its own store list. It does not generate arbitrary launch or join
trees. The two-worker comparison constructs its setup and cleanup
with fixed fresh names. A store before the second fork or an early
join falls outside that comparison. The designated fault and exit
theorems still cover those RAV schedules.

The stepwise comparison excludes recycling, faults, atomics, mutex
transfers, mixed widths and undrained buffers. A native contract is
a theorem about Krishnaswami's mathematical run semantics. There is
no claim about a deployed compiler, a physical machine, fairness
or infinite behavior.

The [source map][previous] identifies Krishnaswami's
`lean/SSA/Std/Example.lean` at `80df7eaef18731316a51ccf036a32b6eb662b033`,
`lean/SSA/RA/{Act,Cur,Sched}.lean` at `418a92e2115fbe42c3517ba368f32d789c8cb00f`
and `lean/SSA/SC/Std/Example.lean` at `029ee33c7f2a022ced9aab709519aa7b191b8c63`.
The designated proof uses his run soundness through
`7f394f5c8c21de5007736dc2c4e6437b224cf017`. Both derivations adapt
his single-worker argument via the serial relay. The interleaving
rule, two-worker programs, comparisons and tests are Silmaril
additions. The original port remains unchanged.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[serial]: sail-serial-workers.md
[previous]: sail-rav-lifetimes.md
[api]: ../../../Silmaril/Machine/MemInterface/V2/Sail/RAVLifetime/Interleaving/Thms.lean
[example]: ../../../Silmaril/Machine/MemInterface/V2/Sail/RAVLifetime/Interleaving/ExampleThms.lean
[defs]: ../../../Silmaril/Machine/MemInterface/V2/Sail/RAVLifetime/Interleaving/Defs.lean
[terms]: ../../../Silmaril/Machine/MemInterface/V2/Sail/RAVLifetime/Interleaving/Example.lean
[store]: ../../../Silmaril/Proofs/Machine/MemInterface/V2/Sail/RAVLifetime/Interleaving/Store.lean
[trace]: ../../../Silmaril/Proofs/Machine/MemInterface/V2/Sail/RAVLifetime/Interleaving/Trace.lean
[exit]: ../../../Silmaril/Proofs/Machine/MemInterface/V2/Sail/RAVLifetime/Interleaving/Exit.lean
[regression]: ../../../Silmaril/Proofs/Machine/MemInterface/V2/Sail/RAVLifetime/Interleaving/Regression.lean
[contracts]: ../../../Silmaril/Machine/MemInterface/V2/Sail/RAVLifetime/Interleaving/Contracts.lean
[statements]: ../../../Silmaril/Machine/MemInterface/V2/Sail/RAVLifetime/Interleaving/ContractDefs.lean
[current]: ../../../Silmaril/Proofs/Machine/MemInterface/V2/Sail/RAVLifetime/Interleaving/DesignatedContract.lean
[legacy]: ../../../Silmaril/Proofs/Machine/MemInterface/V2/Sail/RAVLifetime/Interleaving/LegacyContract.lean
[reuse]: ../../../Silmaril/Proofs/Machine/MemInterface/V2/Sail/RAVLifetime/RelayRegression.lean
