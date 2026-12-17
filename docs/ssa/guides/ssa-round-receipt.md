# When a source round must have received a name

**Neel Krishnaswami** designed *ssa-v2*, the SC pool, its run order and
the (NI) argument in `notes/concurrent/refinement.md` §4.15, “Unif at
the pool”, revision `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The counterexample, replacement premise and Lean proofs here are original
Silmaril work on T4 of that argument. They concern a different question
from invariant safety in §7.14.

**Fixed-start coverage does not force the source to receive the name.**
It can let the target retrieve a cached copy that the source never opens.
Under the uniform run order, a second test can force a receipt in the
*given source schedule*. This works if the earlier outside supplies can
be changed without changing the final publication.

The [(E2) claim in the third reading](ssa-round-disclosure.md) asks about
chains of outside takes. An initially hidden cache can become readable
even under the full round premise. The chain theorem explains when a
second test can still force a source receipt.

## A cache that separates the two claims

Import [`Silmaril.SSA.RoundNames.CachedName.Thms`](../../../Silmaril/SSA/RoundNames/CachedName/Thms.lean).
The [programs](../../../Silmaril/SSA/RoundNames/CachedName/Defs.lean)
are in `SSA.Pool.RoundNames.Receipt.Cache`. They are typed action trees
on `(Designated.SC.Std.model Nat).Mt`, with the standard `Std.Fml.sem`.
`source_valid` and `target_valid` prove validity on runs, including the
stop postcondition, from the per-node safety rules.

Thread 0 owns output cell 3, initially zero, and the whole share of lock 1.
The free lock protects cache cell 2 at any value. The thread has a run
token. Its matching handle belongs to the observer. The stop formula
requires cell 3 at any value and the unheld share of lock 1. Names 4
and 5 are both reserved. The target tree, starting part, id and run
token omit 4.

| Program | Private steps before the observer joins thread 0 |
| --- | --- |
| `publish (.name 4)` | Write 4 to cell 3. Stop with cell 3 and the share. |
| `lookup` | Acquire lock 1. Read cell 2. Release it unchanged. Write the read value to cell 3. Stop with cell 3 and the share. |

The one-line observer `collect` asks for the stopped part with **4** in
cell 3. `supported` and `fits` cover both starts, and `collection`
realizes the source's literal join in both. The cache is the only change.

| Cache value | Source reaches the last cursor | Target reaches it | Coverage of every named observer with the same initial frame |
| --- | --- | --- | --- |
| Name 4 | Yes | Yes | `fixed` |
| Name 5 | Yes | No, by `distinguished` | Excluded by `changed` |

At the first start, `prelude` restores the exact source configuration
and scheduler reservation before any outside move. The target can then
follow any source run. `counterexample` exhibits the source's two private
steps and a directly accessible stopped part. Neither step takes a payload,
even though the initial table counts as [prior supply](ssa-round-names.md).
At the second start, `cleared` and the literal join history rule out a
matching target path. `not_ordered` also proves that the programs fail
`LeR` by applying the receipt theorem below. This example does **not**
refute Unif or settle (NI) under its full premises.

## Test a second start

Import [`Silmaril.SSA.RoundNames.Receipt.Thms`](../../../Silmaril/SSA/RoundNames/Receipt/Thms.lean).
The [definitions](../../../Silmaril/SSA/RoundNames/Receipt/Defs.lean)
live in `SSA.Pool.RoundNames.Receipt`. The main theorem `leR_took` works
for the standard heap, with persistence and no-invention laws on base
actions. The [receipt client](../../../tests/ssa/RoundNames/Receipt.lean)
discharges them for the standard machine of threads.

1. Keep the native source path as `Logged`. Alongside the public events
   it retains each selected step's actor, endpoints and name sets.
   `Logged.along` forgets the private steps and `Logged.trans` concatenates
   both lists. `log_recording` uses [script histories](../ssa-v2/comparisons/pool-scripts.md)
   through a given cursor and trailing selected stretch. A recording
   can admit several lists. The receipt theorem applies to each legal list.
2. Reserve the name `w` and prove `Apart w` for the target's private
   start. The source tree may still mention it. Choose editable slots
   `keys` and a second supported initial table without any free or stopped
   payload containing `w`. `Patch` allows changes only to such payloads
   at those slots. Each replacement satisfies the same formula, owns the
   same heap addresses and has identical tokens. The second observer is
   named and supported at the same reservation. Its initial part has
   the same layout. `Patch.fits` constructs the second fit.
3. Discharge `Outside` on each earlier public event. This local check
   uses a map on observer states. A replacement move must preserve the
   mark, made and learnt sets, the table relation and the frame layout,
   and cannot deposit `w`. It need not reproduce another round's code.
   `Outside.keep` suffices when neither direction transfers `w`.
   `Outside.quiet`, `.newlock`, `.release` and `.stop` construct changed
   events from the observer and resource splits. The stop rule also
   checks the case of a detached thread. The
   [deposit client](../../../tests/ssa/RoundNames/Deposit.lean) replays a
   real outside lock creation while replacing the deposited name.
4. Cut at a directly readable free or stopped part containing `w`, with
   a corresponding outside share or handle. `Exposed` requires this
   slot to be outside `keys`. For a literal script with only its
   initial table changed, `script_took` checks the two transfer directions
   on the first `n` lines via `Script.mem_history`. The script's initial
   known set may be smaller than the scheduler's.

**Why this works.** Without a receipt, `Logged.replay` transports the
source prefix. Private table nodes see the same inputs. Persistence moves
safe base actions to the new heap frame. Its support is already within
the reservation, so even when a step learns a different set, the next
scheduler reservation is equal. Fork preserves the child, run token and
fresh id. The unedited read still succeeds. But [`covers_access`](ssa-round-names.md)
requires a prior supply at this second start, where all such supplies
have been removed. `covers_took` needs finite coverage only at this
second table and frame, plus validity of both programs. `leR_took`
gets those premises from the order.

The witness is a member of the original list of turns. `Turn.took`
requires a native join, acquire or destroy with the actual part,
thread continuation and table update. `Turn.received` puts the name
in that actor's part after the step. `before_last` locates the witness
strictly before a final stop, release or newlock. It need not be the
actor who published. Occurrence means nominal support, including tokens.

**Remaining obligation for Unif.** The theorem does not construct the
second test for every round. A formula may require the original value.
The name may occur in an address or token, an earlier observer may open
an edited entry, or a publication may reuse an editable slot. The
sufficient rules need separate justification in such cases. The result
covers finite prefixes with unbounded forks and a direct read. It
does not establish (O), T5, or an infinite family of compatible tests.

The [finite payload substitution theorem](ssa-payload-swap.md) constructs
the second start for standard formulas that omit the name. It covers
readable publications through guards and reuse of a slot when the
outside history transfers no copy of the name.

## Check the development

Run the [RoundNames checks](ssa-round-names.md#reproduce-the-checks)
for all clients, transitive axioms and per-module kernel replay. To
check the library and replay its imports from scratch, also run

```sh
make check CHECK_TARGETS='+Silmaril.SSA.RoundNames.Thms'
LEAN_NUM_THREADS=1 lake env leanchecker --fresh Silmaril.SSA.RoundNames.Thms
node tests/ssa/krishnaswami/check_docs.cjs
```
