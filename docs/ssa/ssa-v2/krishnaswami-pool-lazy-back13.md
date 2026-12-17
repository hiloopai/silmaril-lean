# Reading back a model action and a lazy binding

A lazy SC observer can predict the bindings of an entire sequence
and match a thread's ordinary model action on the liberal side.
These are two parts of the backward simulation. An infinite-run
transfer still needs a simulation of **every** pool step and
observer move.

[Neel Krishnaswami][notice] gives the statements and proofs in
*ssa-v2*, `notes/concurrent/refinement.md` §4.15, thirteenth pass,
and eight files under `lean/SSA/SC/Thread/` at
`35c1ddb8d54016a819c931eaf954b576c48e3f1d` (2026-12-17).
He credits model assistance on the proofs. Silmaril supplies
the module split, [comparison theorem][comparison], clients and
verification. The [twelfth pass][back] keeps its original API.

```lean
module
import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thms

#check SSA.V35c1ddb8.SC.Pool.prAt_of_seq
#check SSA.V35c1ddb8.SC.Pool.LzBack.bind
#check SSA.V35c1ddb8.SC.Pool.back_heap_eq
#check SSA.V35c1ddb8.SC.Pool.back_step_base
#check SSA.V35c1ddb8.SC.Pool.back_inf_of
#check SSA.V35c1ddb8.SC.Pool.LzBack.enlarge_iff
```

## What the proofs give

The [name table][names] lists the owner of each public name.
Import a single `Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.<stem>.Thms`
to use one part. The underlying lazy states, instrumented system
and `BackPool` are shared with `SSA.V2a3fbcd1.SC.Pool`.
Ten lemmas moved out of the publication file in the source keep
their existing owners here.

| Source module | What a caller can use |
| --- | --- |
| [PoolLazyBack][defs] | New `Proph`, table and observer constraints, source invariants, relation and two transition obligations |
| [PoolLazyBackLem][lem] | Fixing seen names under the future permutation, and frame compatibility at a rest state |
| [PoolLazyProph][pr] | `prAt_of_seq` gives one list for all indices of a transition sequence of `bkSys` beside `Env.lazyOf` |
| [PoolLazyBackBind][bind] | `LzBack.bind` preserves the relation with the same target and source part through a chain of bindings |
| [PoolLazyBackHeap][heap] | `back_heap_eq` reconstructs the target heap. `SSA.V35c1ddb8.BigJoin.transfer` regroups non-unit factors by maps in both directions |
| [PoolLazyBackAct][act] | `back_step_base` matches a model action by finite reachability with the target pool unchanged |
| [PoolLazyBackPub][pub] | `back_pub` and `back_move_inr` keep the target unchanged at publication and on leaving the middle state |
| [PoolLazyBackRun][run] | `back_inf_of` transfers infinitely marked runs, conditional on both transition propositions |

The sequence must have empty pool outboxes throughout. At entry,
neither coordinate of a recorded binding may still be waiting.
The new prediction also excludes both coordinates of every past
pair as a future target. It implies the older prediction on the
same state. The binding lemma needs the successor prediction,
equivariance of ownership and `l.given ⊆ D`. It covers the
renaming alone. The move that follows is a separate obligation.

The heap equation uses the prophecy, pool, table, observer and
invariant records, an empty source outbox and the two products.
It gives a join of **model states**. For the model-action case
supply W1, persistence of every action, no invention, an
equivariant result map, the relation, `Known`, fit, the fresh step
at a base node, safe actions and an empty source outbox. The proof
constructs one liberal move. The public conclusion is `Reach`.

The [transfer client][clients] chooses the list before requesting
`BackStepOk`, `BackMoveOk` and a related initial target for that list.
Transfer also needs infinitely many marks, safe actions and
**`Known` at every index**. No fairness hypothesis is added.

## Two changes that affect callers

A held lock copy at a name outside `x.priv` can be stale.
`BackTbl.lk` now reads the source table there. It still reads a
free copy or an entry that the rest created. The `heldCopy` client
proves the two table rules incompatible if the source has already
released the lock. This is a conditional statement about tables.

Let `U` be the set of future targets. The new `BackLib.free` says
that the target's free set is exactly `x.env.free ∪ (U ∖ D)`.
Growing the known domain can therefore invalidate a fixed target.
The author removes `LzBack.mono_D`. The historical theorem still
holds for the earlier relation.

The independent [`LzBack.enlarge_iff`][comparison] characterizes
the exception exactly. Given the relation at `D` and `D ⊆ D₁`,
it holds at `D₁` with everything else unchanged if and only if
`x'.free ∩ D₁ ⊆ x.env.free`. The [standard SC witness][example]
starts with a prediction `[(0, 1)]`, a waiting stand-in 0 and an
empty old free set. The fixed target reserves 1. Both
configurations fit, and the **full relation** holds at `{0}` but
fails at `{0, 1}`. These are supplied states with a prediction.
There is no claim that the binding occurs or that the states are
reachable from initialization.

## Boundary at this pin

The invariant still sits inside `LzBack`. It records products
and supports of the old observer, token separation, roots of
entries and `pcIn`. The proposed removal of roots and separation
of source invariants in the note have yet to be implemented at
this pin. Preservation along a whole run, the initial related
target, both full transition proofs, partial equivariance and
the divergence argument remain open here. Neither the changes
to the relation nor the example refute pool uniformity.

The [next revision](krishnaswami-pool-lazy-inv.md) separates the
source invariant from the target conditions and removes the root
assignment. A two-step run explains the change to the ghost.

## Reproduce

The [delta][delta] records thirteen paths at the previous Lean
release, the immediate parent `e397b14c6044236510a9a9b4d65f5a143fff5a9f`,
and the pin. Only the refinement note changed between the first
two revisions. The [checker][check] compares 101 declaration
scripts including the two private lemmas. The [compiler audit][audit]
compares 186 signatures, including projections, constructors,
recursors and derived instances. It checks definition values,
recursor rules and ten generated helpers. It normalizes dependency
names, finite-set union and the numbered proof fields of the two
derived equality tests. The latter are compared by proposition
with negation expanded. The 74 source theorems and the independent
comparison each have a checked reference to a privately imported
proof. The [replay][replay] checks transitive axioms and owners in
both import orders. It excludes two unsafe compiler implementations
of constructor indices from the roots and rejects any unsafe or
partial constant in the proof closure.

```bash
set -eu
m=Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thms
t=tests/ssa/lazy-back13
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "$t/Examples.lean" | xargs)
make check CHECK_TARGETS="+$m $deps"
python3 "$t/check_source.py"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 8 KrishnaswamiPoolLazyBack13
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

Set `SSA_SOURCE` to the local Git repository containing the three
revisions. Run `python3 tests/ssa/lazy-back13/check_source.py "$SSA_SOURCE"`
in Silmaril. The offline check above uses pinned fingerprints.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[back]: krishnaswami-pool-lazy-back.md
[comparison]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyBack13/Comparison/Thms.lean
[defs]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyBack13/Thread/PoolLazyBack/Defs.lean
[lem]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyBack13/Thread/PoolLazyBackLem/Thms.lean
[pr]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyBack13/Thread/PoolLazyProph/Thms.lean
[bind]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyBack13/Thread/PoolLazyBackBind/Thms.lean
[heap]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyBack13/Thread/PoolLazyBackHeap/Thms.lean
[act]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyBack13/Thread/PoolLazyBackAct/Thms.lean
[pub]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyBack13/Thread/PoolLazyBackPub/Thms.lean
[run]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyBack13/Thread/PoolLazyBackRun/Thms.lean
[clients]: ../../../tests/ssa/lazy-back13/Clients.lean
[example]: ../../../tests/ssa/lazy-back13/Examples.lean
[names]: pool-lazy-back13-names.tsv
[delta]: delta-pool-lazy-back13.tsv
[check]: ../../../tests/ssa/lazy-back13/check_source.py
[audit]: ../../../tests/ssa/lazy-back13/Audit.lean
[replay]: ../../../tests/ssa/lazy-back13/Replay.lean
