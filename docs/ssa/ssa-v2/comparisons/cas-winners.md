# When must compare-and-swap write?

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/ra/cas.md` §§6 and
7.1, at `e12336bd2bf1086fc0c25a4b0fdf748215ba19a5`, gives the two
programs and the release/acquire (RA) semantics. See the [original pin
and third-party credits][notice]. The results below are new Silmaril
proofs on his [atomic machine][machine], [scheduler][sched] and
[protocols][protocols]. The frozen ports are unchanged.

* **Two contenders on a fresh zero.** The closed §6 pool terminates in nine
  steps. Exactly one CAS writes. Either contender can win.
* **An exclusive owner releasing a binary lock.** A successful CAS is
  possible. It is forced exactly when the owner's view is strictly past
  every free entry in the lock history. Acquisition establishes this
  condition and continued ownership preserves it.

## The two forks in §6

Import [`Silmaril.SSA.CASWinners.Thms`][ssa]. Names below are relative
to `SSA.CASWinners`. [`Flip.program`][program] transcribes `flip_cas`
as a tree of the erased RA pool. Allocate a fresh atomic location at 0,
fork one child for `cas(0,1)` and another for `cas(0,2)`, join both,
unshare the cell, free it and observe the value returned by unshare.
Each child ignores its reply and stops. The first child may act before
the second fork.

The [pool theorems][flip] allow arbitrary initial memory and main view.
The tree must have finite support, as required by the nominal scheduler.
`Flip.supported` discharges this for an equivariant observation.

| Theorem | What it says |
| --- | --- |
| `Flip.counted_iff` | Forgetting the count gives exactly the original `RPoolExitsV`, including private names, result, final main view and memory. |
| `Flip.exactly_one` | Every counted exit has one write and observes either 1 or 2. |
| `Flip.exits_iff` | Either contender can win in a run through both joins and cleanup. |
| `Flip.total` | No run faults, deadlocks or diverges in the RA scheduler. |
| `Flip.reached_exits` | Every reachable configuration can complete. |
| `Flip.length` | Every complete run takes exactly nine steps in the scheduler's own `RPoolExitsN9BA`. |

The counter adds one when a history grows at the end while retaining
its first timestamp. In this program [step inversion][steps] identifies
that event with a successful CAS. Allocation, a miss, a fork or join,
the singleton reset at unshare and removal at free all count zero.
Before the first CAS there is only the initial 0. After it, the latest
value excludes another success. A read of the older 0 cannot write
because its successor slot is occupied.

For termination, [count the steps still to do][plan]. The parent
budgets two steps per fork and transfers one to the new child.
A waiting join has a child with a CAS still to do. Its inherited view
covers initialization, so that action has an outcome. When the child
stops, the join is ready. Stop itself costs no step. Thus [each pool
step][budget] spends one unit and [progress][progress] holds until
the count reaches zero. No fairness assumption is needed. This bound
is for the closed pool, with no external threads or idle steps.

The [pool client][pool] observes the number, then tests equality to
1 and constructs both boolean exits in nine steps. The tree omits
logical annotations. [Choice in the source calculus](cas-choice.md)
proves equality with `flip` for closed RA outcomes and gives a
source context that distinguishes their physical histories.
In the [caller rules](cas-stage.md) each CAS needs a
positive token fraction and a valid resource exchange on success.
Unshare needs the fractions reassembled into a whole token. No typing
derivation for the two forks is assumed or supplied. Krishnaswami's
[run triples](../krishnaswami-run-triples.md) include the RA proofs
from `a7365905`. His [typed `casOnce`](../krishnaswami-pool-contexts.md)
runs a single CAS on the machine with observations.

## Two issued CAS steps on an existing history

The [outcome rules](cas-outcomes.md) admit a mismatch from any readable
different value. A message is readable at or above the incoming timestamp,
and the last message is always readable. [`Past h w n`][defs] means every
value different from `w` occurred strictly before `n`. [`mustWrite_iff`][view]
requires a consecutive history, a view covering its first timestamp, a
matching last value and `Past`. The conclusion includes existence of a
success. A missing cell or a view predating initialization cannot satisfy it.

Take two adjacent CAS steps at the same location with expected value
`w`, independent incoming views and desired values `d` then `c`.
Assume a consecutive history and both views covering initialization.
The [competition API][comp] gives exact tests.

| Question | Necessary and sufficient condition |
| --- | --- |
| Must exactly one write in this order? `exactly_one_iff` | The last value is `w`, `d ≠ w`, and **at least one** incoming view is past every mismatch. |
| Can both write? `both_write_iff` | The last value is `w` and `d = w`. A same-value success still appends a message. |

For an order-independent guarantee require both desired values to differ
from `w`. They may equal each other. From a singleton `w`,
`contenders_iff` gives the complete pair of replies, views and memories.
The loser acquires the winner's publication. The [boundary client][pair]
also checks a history `0 → 1 → 0` on which two stale observers may
**both miss**, and a same-value first write that lets both succeed.
Intervening writes that reset the word are outside the adjacent-step result.

## CAS unlock in §7.1

A lock family deposits the protected resource `J` at 0 and the empty
part at 1. Other values are impossible. Use a view-monotone meaning
and `Exclusive J`, which forbids joining two holdings of `J` at the
same view. Exclusivity concerns `J`. A token fraction gives access
to the protocol and covers initialization, even when it is the whole
token. It carries no lower bound from a later acquisition.

1. [`owns_of_good`][owner] extracts `Owns` from a live thread's
   subpart in Krishnaswami's `AGood` world. It combines a token and
   `J` with the shared atomic invariant G6 and an arbitrary frame.
2. `owner_history` proves the latest value is 1. Otherwise the last
   deposit and the holder would own compatible copies of `J` at the
   join of their views. Older messages only need satisfiable protocols.
3. `owner_unlock` proves the exact test for `cas(1,0)`. An older 0
   at the view timestamp itself still permits a miss.
4. [`tenure_after_take` and `tenure_after_exchange`][interval] start
   from a winning CAS or an exchange that returned 0. Along any finite
   sequence of actual pool steps, the thread must survive and have
   `Owns` whenever the lock history changes. Its share may vary.
   `pool_view_le` proves its view grows. Each new last entry must be
   held, so no new readable 0 can appear. The final unlock, if issued,
   must succeed. `unlock_after_take` also allows transfer to another
   owner whose view carries the acquisition timestamp, with compatible
   deposits throughout the intervening history.

### Why a snapshot and a triple give weaker guarantees

[`exclusive_snapshot`][snap] builds a history with 0 at time 1 and
a successful acquisition writing 1 at time 2. A whole token and the
exclusive bit at a separate location satisfy G6 together at view 1.
With that view a CAS unlock can either succeed or return 0 without
changing memory or view. With the actual acquiring view it must succeed.
**Only the physical history is produced by the acquisition.** The proof
does not reach the stale ownership assignment from a closed typed program.

The [model triple][triple] `unlock_triple` returns the token and either
success or a mismatch with 0 and the retained `J`. Conversely,
`triple_admits_miss` proves that *every* such triple for the returning
instruction must admit the miss on the original part and view. The
safety clause tests satisfiability of the old protocol, which the
holder's own `J` witnesses. The [lock client][lock] rules out a
success-only postcondition in Krishnaswami's concrete bit instance.
There is no general proof here that arbitrary typed transfers preserve
the cutoff, or that a spinning thread eventually acquires or releases.

## Sail compares the shared word

Import [`Silmaril.Machine.MemInterface.V2.Sail.CASWinners.Thms`][sail].
Use the `AtomicWord` update lemmas for SC, TSO or RA. The word is
mapped, aligned and 32 bits wide. TSO requires the issuer's buffer
empty at the locked step. RA uses the four-byte coherence condition.
For two consecutive updates `two_comparisons` only needs the initial
shared word to match and the first write to change it. It counts
successful comparisons, independently of x86 writeback on mismatch.

Given [`CASStage.Agrees`](cas-stage.md#relating-word-steps),
`owner_word` and `owner_comparison` prove a binary owner sees 1 and
an issued comparison succeeds, even if the paired SSA view is stale.
Sail CAS acquires on success and has no release ordering. Its mismatch
does not acquire the winner's payload. The [Sail RA client][word] shows
why `cas(1,0)` would miss contended state 2. Sail unlock uses release
exchange, which clears 2 as well. These are word-level results with no
pthread or glibc verification claim.

## Reproduce

```sh
set -e
ssa=Silmaril.SSA.CASWinners.Thms
sail=Silmaril.Machine.MemInterface.V2.Sail.CASWinners.Thms
inst=Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.Inst.Thms
make check CHECK_TARGETS="+$ssa +$sail +$inst"
for client in Pool Competition Unlock Sail Audit
do
  lake env lean -DautoImplicit=false -DwarningAsError=true "tests/ssa/cas-winners/$client.lean"
done
lake env leanchecker --fresh "$ssa"
lake env leanchecker --fresh "$sail"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[machine]: ../../../../Silmaril/SSA/Krishnaswami9BA/RA/Atomic/Act/Defs.lean
[sched]: ../../../../Silmaril/SSA/KrishnaswamiDec16/RA/Sched/Defs.lean
[protocols]: ../krishnaswami-protocols.md
[ssa]: ../../../../Silmaril/SSA/CASWinners/Thms.lean
[program]: ../../../../Silmaril/SSA/CASWinners/Flip/Defs.lean
[flip]: ../../../../Silmaril/SSA/CASWinners/Flip/Thms.lean
[plan]: ../../../../Silmaril/Proofs/SSA/CASWinners/Flip/Plan.lean
[budget]: ../../../../Silmaril/Proofs/SSA/CASWinners/Flip/Budget.lean
[progress]: ../../../../Silmaril/Proofs/SSA/CASWinners/Flip/Progress.lean
[steps]: ../../../../Silmaril/Proofs/SSA/CASWinners/Flip/Step.lean
[defs]: ../../../../Silmaril/SSA/CASWinners/Defs.lean
[view]: ../../../../Silmaril/SSA/CASWinners/Visibility/Thms.lean
[comp]: ../../../../Silmaril/SSA/CASWinners/Competition/Thms.lean
[owner]: ../../../../Silmaril/SSA/CASWinners/Ownership/Thms.lean
[interval]: ../../../../Silmaril/SSA/CASWinners/Interval/Thms.lean
[snap]: ../../../../Silmaril/SSA/CASWinners/Snapshot/Thms.lean
[triple]: ../../../../Silmaril/SSA/CASWinners/Triple/Thms.lean
[sail]: ../../../../Silmaril/Machine/MemInterface/V2/Sail/CASWinners/Thms.lean
[pool]: ../../../../tests/ssa/cas-winners/Pool.lean
[pair]: ../../../../tests/ssa/cas-winners/Competition.lean
[lock]: ../../../../tests/ssa/cas-winners/Unlock.lean
[word]: ../../../../tests/ssa/cas-winners/Sail.lean
