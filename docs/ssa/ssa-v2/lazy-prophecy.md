# A single list of future bindings

An SC pool run with no results in its outbox can use a single finite
list to predict all its later lazy bindings. One condition at entry
suffices. The waiting set must avoid both names in every recorded
pair. This holds in particular when the list starts empty.

[Neel Krishnaswami][notice] states the sequence obligation in
*ssa-v2*, `notes/concurrent/refinement.md` §4.15, at
`2a3fbcd13e38ad185ed8acbcb285670799c42afa`. In the
[thirteenth pass][next] at
`35c1ddb8d54016a819c931eaf954b576c48e3f1d`, he strengthens
the prediction and proves `prAt_of_seq` for the instrumented
pool beside `Env.lazyOf`.

The [independent Silmaril extension][thms] (2026-12-17) uses
his backward-move and binding lemmas. It works for the observer
alone, proves an exact existence criterion for the stronger
prediction, and exposes conservation and eventual stabilization.
It also specializes to the [twelfth-pass relation][back].

```lean
module
import Silmaril.SSA.LazyProphecy.Thms

#check SSA.V35c1ddb8.SC.Pool.PrAt.of_moves
#check SSA.V35c1ddb8.SC.Pool.PrAt.exists_iff
#check SSA.V2a3fbcd1.SC.Pool.LzSt.boundApart
#check SSA.V2a3fbcd1.SC.Pool.Env.bound_eq_of_wait_empty
#check SSA.V2a3fbcd1.SC.Pool.PrAt.of_sequence
#check SSA.V2a3fbcd1.SC.Pool.back_inf_of_stable
```

## The observer alone

Take any sequence of states of `Env.lazy M sem E G hid Rs F`.
At each index the state stays unchanged or makes an observer
move with a label other than `cont` (resuming from a result).
There is no constraint on the hiding or marking functions.
Then `PrAt.exists_iff` says that **some list predicts every
state if and only if the entry condition holds**. Necessity
comes from the new `Proph.made` field already at index zero.

`PrAt.of_moves` gives such a list with the three properties
below, using the strengthened `Proph`. It also states that
`wait.card + bound.length` at every index equals its initial
value. The [instrumented client][clients] obtains the move
hypothesis from the author's `bk_tr_cases`. This application uses
empty outboxes. The theorem itself requires no pool or ghost.

## Applying the result to the historical relation

In `SSA.V2a3fbcd1.SC.Pool`, let `f` be a sequence of transitions of `bkSys` beside `Env.lazy`.
Write `xᵢ` for `lzOf (f i).1.2.2`, the rest state, or the saved
successor at a middle state. Supply empty source outboxes at
every index and [`x₀.boundApart`][defs]. Then `PrAt.of_sequence`
produces a list `bs` with three properties.

1. From some index on, `xᵢ.bound = bs`.
2. Its length is at most `x₀.wait.card + x₀.bound.length`.
3. For every index, `bs = pre ++ xᵢ.bound` for some `pre` satisfying
   the author's `Proph pre xᵢ`. The future stand-ins are still waiting,
   the targets are unseen and the targets are pairwise distinct.

No marks, action safety or machine laws are needed for the list.
This is an existence result for an entire sequence. It gives no
finite bound on the index of the last binding.

For the source theorem use `Env.lazyOf`, which hides the liberal
observer's free set. `back_inf_of_stable` accepts **any** list
eventually equal to the recorded list. Two such lists agree at the
larger of their stabilization indices. The [`chooseBeforeTransfer`
client][clients] chooses the list before asking for the two
transition proofs and an initial target related using that list.
Infinitely many marked moves, empty outboxes and safe model
actions are still required. Neither `BackStepOk` nor `BackMoveOk`
is discharged here. This proves no unconditional simulation or
pool uniformity. At `35c1ddb8` the [transfer theorem][run]
also requires `Known` throughout. In the subsequent source
revision `4648594c6300d96144a76f874f32d20dd76526cc`,
`lean/SSA/SC/Thread/PoolLazyBackRun.lean` additionally requires
`BackInvAt` at every index and the initial target conditions
`LzBackT`. The criterion only discharges the prophecy obligation
for the chosen list. It supplies neither a related target nor
source invariant preservation (`BackInvOk`).

In `afterFirstMove`, the move just before the sequence can take
a result. If there were no waiting or recorded names beforehand,
`Env.bound_eq_of_wait_empty` leaves the recorded list empty.
The new waiting set may already be nonempty.

## Why old stand-ins cannot become future targets

A binding swaps both names throughout the state. In particular,
`seen` alone can lose the old stand-in. The [proof][proof] uses
the [author's lemmas][move] on the same support fact as the
[first-disclosure result][seen].
Every finite support contains **both** coordinates of every
recorded pair. A new target requires a support omitting it.
Initial separation also keeps the stand-in being bound out of
the old pairs. So the swap fixes the recorded suffix, and the
binding prepends a fresh pair.

An empty outbox rules out a continuation label on a system move.
Without that label a rest move cannot add stand-ins. Each binding
removes one from `wait` and adds one pair to `bound`, even within
a chain at a single label. The sum of the waiting count and
recorded length is constant.
Once the waiting set has minimum size, the list stays fixed.

Working backwards, the proof keeps each future target distinct
from both coordinates of every past pair. This excludes the
earlier stand-in singled out in §4.15. It handles the swap without
requiring an additional freshness invariant on the whole heap.

## Why the entry condition matters

The [two executions][example] use the standard machine and the
author's `Env.lazyOf`. A thread in the [cached-name example][cache]
has stopped with an output cell containing name 4. An outside join
binds 5 to 4. The observer leaves the middle state and can make
marked quiet moves forever. Every move checks physical fit and
`poolGuards` verifies empty outboxes and action safety at every index.
There are no runnable source threads once this thread has stopped.

| Supplied history | List at the middle state | Consequence |
| --- | --- | --- |
| `[]` | `[(5, 4)]` | `predictedJoin` and `revisedJoin` verify the two predictions at every index. |
| `[(5, 2)]` | `[(5, 4), (4, 2)]` | `overlappingHistory` rules out **every** common list. Its last pair would have to be both `(5, 2)` and `(4, 2)`. |

The pool has a fitting stopped state. Both pending observer
states are supplied. In particular, the overlapping history
has no claim of reachability from an initialized observer.
It refutes the unconditional assertion for arbitrary states.
The earlier prediction can hold despite overlap. In
`constantOverlap`, keeping the initial observer state fixed
would admit the old prediction, while the strengthened one
already fails at entry.

## Reproduce

```bash
set -eu
m=Silmaril.SSA.LazyProphecy.Thms
t=tests/ssa/lazy-prophecy
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "$t/Example.lean" "$t/Clients.lean" | sort -u | xargs)
make check CHECK_TARGETS="+$m $deps"
lake env leanchecker --fresh "$m"
(
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  mkdir -p "$tmp/$t"
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  for name in Clients Example; do
    lake env lean -DautoImplicit=false -DwarningAsError=true -o "$tmp/$t/$name.olean" "$t/$name.lean"
  done
  lake env lean -DautoImplicit=false -DwarningAsError=true --run "$t/Replay.lean"
)
node tests/ssa/krishnaswami/check_docs.cjs
```

The [joint replay][replay] checks both import orders, public and
implementation owners, proof references and all transitive axioms.
It omits only two unsafe compiler implementations of constructor
indices from the roots and rejects unsafe or partial dependencies.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[back]: krishnaswami-pool-lazy-back.md
[seen]: krishnaswami-pool-lazy-seen.md
[defs]: ../../../Silmaril/SSA/LazyProphecy/Defs.lean
[thms]: ../../../Silmaril/SSA/LazyProphecy/Thms.lean
[proof]: ../../../Silmaril/Proofs/SSA/LazyProphecy/Sequence.lean
[cache]: ../../../Silmaril/SSA/RoundNames/CachedName/Thms.lean
[clients]: ../../../tests/ssa/lazy-prophecy/Clients.lean
[example]: ../../../tests/ssa/lazy-prophecy/Example.lean
[replay]: ../../../tests/ssa/lazy-prophecy/Replay.lean
[next]: krishnaswami-pool-lazy-back13.md
[move]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyBack13/Thread/PoolLazyProph/Thms.lean
[run]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyBack13/Thread/PoolLazyBackRun/Thms.lean
