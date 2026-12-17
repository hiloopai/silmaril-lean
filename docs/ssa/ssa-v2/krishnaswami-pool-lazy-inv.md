# Why a destroyed lock stays in the ghost

A thread creates lock 1 and destroys it. Its table is empty
again, but the history of created names still contains 1.
The [two-step SC example][example] shows why the source invariant
of a backward simulation cannot require that every name in this
history is still in the table.

[Neel Krishnaswami][notice] revises the relation and its proofs
in *ssa-v2*, `notes/concurrent/refinement.md` §4.15, thirteenth
pass, repairs of the sixth reading, at
`4648594c6300d96144a76f874f32d20dd76526cc` (2026-12-17).
Silmaril supplies the module split, independent examples and
verification. The [earlier proofs][prior] keep their original
hypotheses and owners.

```lean
module
import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thms

#check SSA.V4648594c.SC.Pool.LzBack.iff
#check SSA.V4648594c.SC.Pool.BackInvOk
#check SSA.V4648594c.SC.Pool.backInv_of_seq
#check SSA.V4648594c.SC.Pool.back_inf_of
```

## Three obligations

In the [definitions][defs], `BkGh` stores just the set `Pc`.
A pool step unions the newly added table keys into this set.
An observer move leaves it alone. There is no root assignment.

[`LzBack.iff`][iff] splits the full relation into the target
conditions `LzBackT` and the source invariant `BackInv`. The
former includes the prophecy, the relative pool and table
equations, compatibility with frames, the target domain bound
and target fit. `BackInvAt` evaluates the latter at a state of
the system with the ghost.

| Proposition | What still needs proof at this pin |
| --- | --- |
| `BackInvOk` | Each source transition preserves the invariant when the names are known before the transition and both outboxes are empty |
| `BackStepOk` | Given the invariant before and after a pool step, match it by finite target reachability |
| `BackMoveOk` | Given both invariants, match an observer move by a finite target path, with a mark required if the source move is marked |

The [sequence theorem][run] `backInv_of_seq` propagates the
initial invariant **assuming** `BackInvOk`, empty outboxes and
`Known` throughout. `back_inf_of` instead takes the invariant
at every index. It requires both simulation propositions, the
initial target relation, infinitely many marked moves, action
safety, empty outboxes, `Known` and the prophecy throughout.
The [client][clients] combines these theorems with `prAt_of_seq`
and `LzBack.iff`. It requires separation of past bindings from
waiting names at entry and retains all three obligations.

The change removes `pcIn` and the root clauses. In particular,
the formula constraint of `tsThOut` goes away. Three new fields
matter.

- `pcFree` separates the history from both waiting names
  and the old observer's free names.
- `tokOut` excludes historical names from the support of
  any run-token formula at an id outside the history.
- `deadThr` prevents a parked handle's id from naming a
  thread of either the source pool or the rest pool.

The [projection client][clients] forgets roots in an earlier
instrumented transition. Conversely, `liftStep` lifts a pool
step from any historical root assignment with the same name
set. Neither result transports the invariant. In `lockHistory`, thread 0
runs the standard machine with an empty lock invariant, empty
initial resources, a lazy start over a liberal start, and an
empty history. Both steps check fit and freshness.
`afterDestroy` proves the new source invariant directly at the
reached endpoint and excludes the old invariant for **every**
assignment of roots with that history. This is an execution
of the instrumented pool. It supplies no general preservation
proof or related target.

At this revision the proposed stripping premise for a stop by
`LzThr.out` remains in the note. The existing premise on
`LzPub.stop` covers a different move. The binding proof covers
the relation alone. The remaining target transitions, partial
equivariance, the stage argument and divergence remain open.
The later note-only revision
`1e82f20eee2c7bb50d592d0b1e80aaf1c300166f` (§4.15, fourteenth
pass) also calls out construction of the initial target for the
list chosen from the run. This release establishes no
unconditional `Unif` result.

An [independent construction](lazy-target.md) now supplies the initial
target for the chosen list under explicit conditions on the handoff
and the peers. The source release retains its hypotheses.

## Source inventory

The [nine-path delta][delta] is relative to
`35c1ddb8d54016a819c931eaf954b576c48e3f1d`.
The five directly changed files under `lean/SSA/SC/Thread/` are
`PoolLazyBack`, `PoolLazyBackAct`, `PoolLazyBackBind`,
`PoolLazyBackPub` and `PoolLazyBackRun`. Ten theorem types
in unchanged files depend on the new ghost or invariant.

| Unchanged file | Recompiled theorems |
| --- | --- |
| [PoolLazyBackHeap][heap] | `heap_src`, `heap_old`, `heap_rst`, `heap_cover_lib`, `heap_cover_tgt`, `back_heap_eq` |
| [PoolLazyBackLem][lem] | `LzBack.intro_inl`, `LzBack.heap_inl` |
| [PoolLazyProph][pr] | `bk_tr_cases`, `prAt_of_seq` |

The [name table][names] identifies the public constant for every
entry. Of 187 entries, 71 new or affected declarations and
three recursors have the new owner. Two unchanged functions,
`LIx.toR` and `RIx.toL`, also have new names so their generated
equation proofs cannot collide across imports. `indexMaps`
checks both function equalities by reflexivity. The remaining
111 entries retain their earlier owners, including the prediction
`PrAt` and the two index types.

## Reproduce

The [source checker][check] compares 106 declaration scripts.
Its [compiler export][audit] checks 187 signatures, definition
bodies, recursor rules, derived instances, ten generated helpers
and all 76 public proof references. It uses the normalizations
in the [earlier audit][prior]. The [joint replay][replay] checks
both orders together with the historical APIs and both clients.
It excludes the two compiler implementations of constructor
indices and rejects unsafe or partial dependencies.

```bash
set -eu
m=Silmaril.SSA.KrishnaswamiPoolLazyInv.Thms
t=tests/ssa/lazy-inv
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "$t/Examples.lean" | xargs)
make check CHECK_TARGETS="+$m $deps"
python3 "$t/check_source.py"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 8 KrishnaswamiPoolLazyInv
lake env leanchecker --fresh "$m"
(
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  mkdir -p "$tmp/$t"
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  for name in Clients Examples; do
    lake env lean -DautoImplicit=false -DwarningAsError=true -o "$tmp/$t/$name.olean" "$t/$name.lean"
  done
  lake env lean -DautoImplicit=false -DwarningAsError=true --run "$t/Replay.lean"
)
node tests/ssa/krishnaswami/check_docs.cjs
```

For a direct comparison, build the following in the local pinned
author project under Lean 4.34.0.

```bash
lake build +SSA.SC.Thread.PoolLazyBackAct +SSA.SC.Thread.PoolLazyBackBind \
  +SSA.SC.Thread.PoolLazyBackPub +SSA.SC.Thread.PoolLazyBackRun
```

Set `SSA_SOURCE` to the local Git repository containing the two
revisions. Run `python3 tests/ssa/lazy-inv/check_source.py "$SSA_SOURCE"`
in Silmaril. The offline check above uses pinned fingerprints.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[prior]: krishnaswami-pool-lazy-back13.md
[defs]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyInv/Thread/PoolLazyBack/Defs.lean
[lem]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyInv/Thread/PoolLazyBackLem/Thms.lean
[pr]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyInv/Thread/PoolLazyProph/Thms.lean
[heap]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyInv/Thread/PoolLazyBackHeap/Thms.lean
[run]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyInv/Thread/PoolLazyBackRun/Thms.lean
[clients]: ../../../tests/ssa/lazy-inv/Clients.lean
[example]: ../../../tests/ssa/lazy-inv/Examples.lean
[names]: pool-lazy-inv-names.tsv
[delta]: delta-pool-lazy-inv.tsv
[check]: ../../../tests/ssa/lazy-inv/check_source.py
[audit]: ../../../tests/ssa/lazy-inv/Audit.lean
[replay]: ../../../tests/ssa/lazy-inv/Replay.lean
[iff]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyInv/Thread/PoolLazyBack/Thms.lean
