# Serial workers sharing one byte

**[Neel Krishnaswami][notices]** wrote *SSA-v2*, its concurrent separation
logic (CSL), the non-atomic RAV machine and scheduler, and the verified
fork/join handoff `prog1`. This independent Silmaril extension proves
a family of programs using his rules. With initializer 0 and payload
list `[1]`, both typed programs are definitionally equal to his originals.
The [earlier two-worker bridge][previous] also runs a separate private
allocation before the handoff.

For **any finite list of bytes**, every RAV exit returns the last byte
or the initializer if the list is empty. Under the layout and freshness
conditions below, a paired run exists. It spends one allocator
generation and restores the passive bytes and the exact RAV history.
The passive history can be stale at the parent's view.

Import [`Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay`][api].
The namespace is `Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay`.

The [disjoint worker comparison](sail-interleavings.md) permits overlapping
lifetimes and preserves the intermediate states of both executions.

## Program and observations

[The two closed terms][defs] take an initializer and a list of payloads.
Sail follows the legacy SSA nodes. RAV runs the designated term after
ghost erasure. The pool supplies the address and child IDs dynamically.
A job pairs the chosen child ID with the payload from the program.

| Phase | Sail turns | RAV binders in order |
| --- | --- | --- |
| Start | Main allocates and privately initializes the byte at `a`. | `{a}` |
| Each job `(i, d)` | Main forks `i`. The child writes `d` and finishes. Main joins `i`. | `{i}, ∅, ∅` |
| Exit | Main reads the byte, frees the ticket and finishes with the value read. | `∅, ∅` |

With `n` workers, there are `4n + 4` Sail turns and `3n + 3` raw RAV steps.
A finish acknowledges an ended thread without advancing RAV. A prefix
ending before a finish and the prefix including that finish have the
same raw endpoint. The chosen Sail cut determines which acknowledgements
to insert. Empty binders for real steps remain in the list.

`Handoff.Compatible` requires byte agreement with the erased history, a
valid allocator table, a fresh address for the erased heap and room for
a positive one-byte layout in the 64-bit address space. `Reserve` also
checks the full initial views and history, including names inside
payloads and publications. Child IDs are nonzero, distinct from the
address and pairwise distinct. `reserve_exists` supplies such natural
number IDs for any payload list once the address is fresh. Only one
worker runs at a time. The allocation remains live across all joins.

## What the induction proves

| Declaration | Conclusion |
| --- | --- |
| `derived`, `Legacy.derived`, `native` | Both typed CSL derivations and the designated native contract hold in both modes. The postcondition and effect are given in [the contracts][contracts]. |
| `no_faults`, `returns` | The actual RAV pool cannot fault. Every raw exit has the specified numeric value. These statements need neither a Sail layout nor a fixed binder list. |
| `parent_current`, `hand_back` | Each round returns currency of the separated byte to main. Between the child's write and the join, a direct read probe by main faults even for an unchanged payload. Main is waiting for join during that interval. |
| `round_append`, `relay_iff`, `raw_iff` | At the data level the joined write has the endpoint of a store by main. At exit only the parent's clock coordinate at `a` changes. Every clock `w > n` is possible, and no smaller clock works. |
| `correspondence`, `checked_iff` | For any proposed load byte, allocator endpoint and clock `w > n`, checked Sail execution is equivalent to a raw exit with that value and clock and the specified allocator result. All old blocks survive and the generation counter advances by one. |
| `complete`, `raw_iff_coupled` | Construct a paired execution or match the exact given RAV pool, views and history. Both pools are done with the same value. |
| `prefix_iff_coupled`, `checked_prefix` | At any cut of the successful word, preserve a given raw RAV endpoint or a given checked Sail heap, respectively. Neither direction takes a completed run, an offer sequence or a safety premise on a dispatcher. |
| `backing_iff`, `drained_iff` | For any word from the typed entry, checked calls agree with synchronized Sail RA and with FIFO execution between drained endpoints. The lifetime ledger masks retired bytes. |

[Control][control] uses the pending typed nodes. Until the child ends,
main waits and only the child can step. Join restores the singleton pool.
The cell address alone supports the remaining code.
[Reflection][raw] determines each read from the current separated byte,
then uses the existing serial inversion for every raw prefix.
[Coupling][bridge] constructs the calls at all cuts, with agreement on
the erased bytes. It never equates the Sail generation or backing clocks
with RAV timestamps.

## Why the worker IDs must be distinct

The [regressions][tests] run initializer 0 and payloads `[1, 2]` at
address 8, choosing ID 20 twice. The raw RAV scheduler terminates with
2 and final clock 3 on these ordered binders.

```text
{8}, {20}, ∅, ∅, {20}, ∅, ∅, ∅, ∅
```

RAV drops the joined worker from the pool and views. ID 20 is fresh
again at the second fork. Sail keeps a continuous set of known names.
`distinct_of_binders` rules out **every** continuous offer path with
these labels, even from another program or cut. `admits_iff_distinct`
proves the converse for this family under layout and initial freshness.
A union of binders loses the repeated occurrence. The counterexample
concerns exact ordered names and makes no claim about comparisons that
rename each fork or observe only the return value.

## Construct an execution

Save the following as `Client.lean`. The only inputs beyond the program
are a compatible heap and a fresh address.

```lean
module
import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay

open Silmaril.Machine.MemInterface.V2.Sail RAVLifetime LifetimeOwnership
open Silmaril.X86.MemoryModel.Tso (Byte Execution)

theorem any_workers {V : View} {g : History} {h : Alloc.Heap} {a : Nat}
    (ok : Handoff.Compatible (SSA.RAV.erase g) h a) (fresh : Fresh (initial V g) a)
    (b : Byte) (ds : List Byte) :
    ∃ ps q τ z, ps.map Prod.snd = ds ∧
      Coupled (Relay.entry b ds g h) h (Relay.target b ds) (initial V g)
        (Relay.relay ⟨a, h.table.next⟩ b (Relay.result b ds) ps) q (Handoff.result h) τ z ∧
      τ.Done (SchedulerRA.value (Relay.result b ds)) := by
  obtain ⟨ps, rfl, ns⟩ := Relay.reserve_exists (c := ⟨a, h.table.next⟩) (initial V g) fresh ds
  obtain ⟨q, τ, z, path, _, ret⟩ := Relay.complete ok ns b
  rw [Relay.last_eq] at path ret
  exact ⟨ps, q, τ, z, rfl, path, ret⟩
```

```sh
lake --wfail build +Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.RelayRegression
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
```

## Limits and provenance

There is no fixed upper bound on the length of the finite list. The
proof uses one cell, one live child at a time and successful non-atomic
byte operations. It excludes address recycling, concurrent allocator
internals, mixed-width accesses, exceptions, other schedulers, infinite
runs and hardware. FIFO allocation and free require drained inputs.
A drained prefix may have different flush choices from a longer run.
Arbitrary undrained shared-memory snapshots are outside the equivalence.

The [source map][previous] records Krishnaswami's original
`lean/SSA/Std/Example.lean` at `80df7eaef18731316a51ccf036a32b6eb662b033`,
the RAV scheduler at `418a92e2115fbe42c3517ba368f32d789c8cb00f`, the
designated `lean/SSA/SC/Std/Example.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`, and run soundness through
`7f394f5c8c21de5007736dc2c4e6437b224cf017`. The legacy and designated
derivation proofs adapt his one-worker derivations. The list induction,
clock characterization, operational correspondence, ID result and tests
are independent Silmaril work.

[notices]: ../../../NOTICES/KrishnaswamiSSA/README.md
[previous]: sail-rav-lifetimes.md
[api]: ../../../Silmaril/Machine/MemInterface/V2/Sail/RAVLifetime/Relay.lean
[defs]: ../../../Silmaril/Machine/MemInterface/V2/Sail/RAVLifetime/RelayDefs.lean
[contracts]: ../../../Silmaril/Machine/MemInterface/V2/Sail/RAVLifetime/RelayContracts.lean
[control]: ../../../Silmaril/Proofs/Machine/MemInterface/V2/Sail/RAVLifetime/RelayControl.lean
[raw]: ../../../Silmaril/Proofs/Machine/MemInterface/V2/Sail/RAVLifetime/RelayRaw.lean
[bridge]: ../../../Silmaril/Proofs/Machine/MemInterface/V2/Sail/RAVLifetime/RelayBridge.lean
[tests]: ../../../Silmaril/Proofs/Machine/MemInterface/V2/Sail/RAVLifetime/RelayRegression.lean
