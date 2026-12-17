# When the lazy SC observer can check a stop

A stop label can contain a resource even when the thread has no table
entry. Can the lazy observer require that this resource contain no
tokens at the rest's private keys?

**Yes from a fitting lazy start in the standard model.** Every reachable
system move still works with the same label, mark and successor. A
supplied initial state with private keys can behave differently, even
if the single-thread pool fits and the names satisfy `Start`.

The [standard backward simulation examples](standard-lazy-back.md)
show how the additional learned-name check at `292a0645` can remove
an infinitely marked run even from a fitting one-thread start.

[Neel Krishnaswami][notice] proposes the check in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, fourteenth pass, “Four more
repairs”, item 3 at `acc83fbe422fbbfd473dd95b4902e70a8811e6bc`.
The Lean tree there is the same as at
`4648594c6300d96144a76f874f32d20dd76526cc`.
In `lean/SSA/SC/Thread/PoolLazy.lean`, [the published observer][observer]
already checks `LzPub.stop`. The note extends that condition to stops
from a rest thread and from the underlying observer.

Silmaril's [comparison environment][defs], proofs and clients are
independent work dated 2026-12-17. They isolate **just the stop
condition** in the note. The author’s observer and
[backward relation][back] retain their original definitions.

```lean
module
import Silmaril.SSA.LazyStopOrigin.Standard.Thms

open SSA.Pool.StopOrigin

#check of_reach
#check permission_iff
#check at_start
#check simulate_no_orphan
#check entry_keys
```

## What the two systems agree on

`guardedRest` adds `stripTok x.priv p = p` when the label is
`node (stop a p)`. This protects **keys** of handles, lock cells and
run tokens. It leaves the heap and names inside formulas alone.
`guarded_eq` identifies `guarded` with late binding over that rest
layer. `permission_iff` states the exact check on the original
permission. Binding needs a name given by the label, and a stop gives
none. The move out of a middle state is quiet. `named` transfers
the permutation and naming laws.

The [general header][api] gives three routes to `RunAgreement`.

| Theorem | Sufficient initial conditions |
| --- | --- |
| `at_start` | A fitting one-thread `Start`, empty rest-private set and `TokNamed` (F). The private set is empty at `LzSt.start`. |
| `simulate` | Any fitting pool. The initial domain supports the whole, contains the waiting names and names the lazy observer. The rest-private set is empty and (F) holds. |
| `simulate_no_orphan` | Any fitting pool whose whole has no nontrivial orphan. Private keys are unrestricted. Neither (F) nor namedness is needed. |

Pool steps and step-only divergence (`Div`) are unchanged everywhere.
At each state reachable from the chosen start, system moves agree in
both directions for each mark and successor. The reachable states and
the existence of an infinitely marked run (`Inf`) agree. Under the
hypotheses of `simulate`, `permit` preserves even the particular made
set, learned set and label of a permission used with a pool move.
It need not preserve unused permissions.

There is no support bound on the initial **tree** in `at_start`.
Replacing it by bottom leaves the fitting whole unchanged and lets
`Start` supply support for the whole. The [two-layer client][clients]
uses the author's `Env.lazyOf` with the liberal observer underneath
and `Std.tokNamed` for (F).

## Why a missing table entry matters

A `NontrivialOrphan` at `a` has no thread-table entry, has a run token
for `Q` in the fitting whole, and some part in `sem Q` differs from
`emp`. Agreement allows such a token. The [transition proof][trans]
and [induction on runs][run] show that any such token at the end
already existed **at the same address with the same formula and no
entry** at the start. This direction does not assert persistence of
an initial token. A stop can consume it.

A fork creates an entry together with the token. A join removes a
stopped entry, which has no run token. Detach can leave a token
without its entry, but the formula then admits only `emp`.
Transfers between slots do not introduce new run-token formulas.

For an environment stop with an entry, `stop_cases` makes the
payload a subpart of the displayed resource. Its keys are already
visible. Without an entry, `EAct.gone` checks membership in the
formula and removes the run token. It does **not** take the labelled
part from the observer. A nonempty label traces back to an initial
nontrivial orphan. By (F) its token keys lie in the support of the
formula, hence in the initial domain. The [private-key invariant][keys]
keeps generated keys outside that domain. Each swap fixes the private
set because neither the stand-in nor its replacement belongs to it.
These two cases give the [simulation][sim].

## Consequence for the initial backward target

A pool stop with no entry, `Step.stopRest`, adds the thread's part to
the rest slot. [`rest_invariant`][slots] reduces preservation of a
property of that slot to additions allowed by **initial** nontrivial
orphans. Under (F), `slots_of_start` bounds all its token keys by
the initial domain. Separately, `token_ids` keeps the pool's
run-token IDs among its live and returned threads if initially so.

[Standard SC][std] gives a stronger fact. By induction on the
formula body, a satisfying part has an empty run-token map.
`rest_runs` therefore preserves the rest slot's exact run-token map
along every finite run. It need not preserve the heap or the other
two token maps.

From a one-thread configuration the rest map starts empty. With no
result pending, `entry_keys` reduces both token exclusions in
[`Entry.related_of_known`][target] to separation of live thread IDs
from the **old liberal observer's** private set (`libPrivThr` in
the note). [`reachableEntry`][clients] applies the theorem directly.
Its prefix must reach the specified pool, and the source invariant,
live-ID separation and known first handoff are still hypotheses.

## Two standard starts

In the [example][example], the table is empty, the environment holds
run token 1, and its formula describes a handle at 2. The environment
stops 1 with this nonempty label. `orphanStart` proves fit,
`Start` and the marked move before and after adding the check.
`afterPublication` first steps the root to a real outbox result
and matches the marked stop from there.

`suppliedPrivate` changes the initial private set to `{2}`. The
displayed token at 1 is unchanged. The original system still has
the marked move, but the checked system cannot match it at the same
endpoint. This is a supplied observer state. Its reachability from
`LzSt.start` is not asserted. The formula describes the label, and
the example does not claim ownership of the handle it describes.

## Remaining obligations

The check on learned names (`N ⊆ seen` after a move) is separate.
Neither observer here imposes that new condition. For (S5) the
simulation of the rounds beside the underlying environment still
needs fresh stand-ins, the growing permutation, and agreement and
goodness of the observer's own table. This result compares the
**same pool** beside two lazy observers. It does not unfold either
observer into threads of a real pool, provide a recipient `Start`,
prove `BackInvOk`, `BackStepOk` or `BackMoveOk`, or establish
`Unif`. The supplied-state example does not refute `Unif`.

## Reproduce

```bash
set -eu
t=tests/ssa/lazy-stop-origin
m=Silmaril.SSA.LazyStopOrigin.Standard.Thms
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "$t"/*.lean | sort -u | xargs)
other="+Silmaril.SSA.KrishnaswamiPoolLazyInv.Thms +Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thms +Silmaril.SSA.KrishnaswamiPoolLazyBack.Thms"
make check CHECK_TARGETS="$deps $other"
lake env leanchecker --fresh "$m"
(
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  mkdir -p "$tmp/$t"
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  for n in Clients Example; do
    lake env lean -DautoImplicit=false -DwarningAsError=true -o "$tmp/$t/$n.olean" "$t/$n.lean"
  done
  lake env lean -DautoImplicit=false -DwarningAsError=true --run "$t/Replay.lean"
)
node tests/ssa/krishnaswami/check_docs.cjs
```

The [joint replay][replay] checks declared owners, private theorem
references and transitive dependencies in both import orders. The
allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[observer]: krishnaswami-pool-lazy-back.md
[back]: krishnaswami-pool-lazy-inv.md
[target]: lazy-target.md
[defs]: ../../../Silmaril/SSA/LazyStopOrigin/Defs.lean
[api]: ../../../Silmaril/SSA/LazyStopOrigin/Thms.lean
[std]: ../../../Silmaril/SSA/LazyStopOrigin/Standard/Thms.lean
[trans]: ../../../Silmaril/Proofs/SSA/LazyStopOrigin/Transitions.lean
[run]: ../../../Silmaril/Proofs/SSA/LazyStopOrigin/Run.lean
[keys]: ../../../Silmaril/Proofs/SSA/LazyStopOrigin/Keys.lean
[sim]: ../../../Silmaril/Proofs/SSA/LazyStopOrigin/Simulation.lean
[slots]: ../../../Silmaril/Proofs/SSA/LazyStopOrigin/Slots.lean
[clients]: ../../../tests/ssa/lazy-stop-origin/Clients.lean
[example]: ../../../tests/ssa/lazy-stop-origin/Example.lean
[replay]: ../../../tests/ssa/lazy-stop-origin/Replay.lean
