# When can a lazy observer bind a name?

A stand-in can be bound to a name only at the first observer label
that mentions it. Forgetting the value in a thread or a heap cell
cannot make that name eligible again. A separate restriction lets the
underlying observer hide names from the threads of the rest of a loop.

[Neel Krishnaswami][notice] proposed both changes in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, eleventh pass, findings 1 and 2.
His [revised definitions][defs] and [proofs][thms] are from
`lean/SSA/SC/Thread/PoolLazy.lean` at
`93091d3d380baefbd3b15e7991c3e9470559925d`.
Krishnaswami fixed the changes to the statements and credits model
assistance on the proofs. The revision is dated 2026-12-17.
Silmaril supplies the versioned headers, [comparison theorems][compare],
examples and checks. The [tenth-pass observer][old] remains available.

```lean
module
import Silmaril.SSA.KrishnaswamiPoolLazySeen.Thms

#check SSA.SC.Pool.Env.lazy
#check SSA.V93091d3d.SC.Pool.Env.lazy
#check SSA.V93091d3d.SC.Pool.Env.fresh_after_move
#check SSA.V93091d3d.SC.Pool.Env.rest_iff
```

## What the revised observer records

`LzSt.start S Y g q sn` initializes the new field `seen` to `sn`.
To exclude the fixed names `G` from binding, include them in `sn`.
The constructor accepts any `sn`, and `rest_part_start` shows the
underlying part at every such start.

| Set | Role at a rest-layer move from `x` to `y` |
| --- | --- |
| `wait` | Every label avoids both waiting sets. New waiting names come from the made set `B`. |
| `hid x.env` | Thread and publication labels avoid these names. An inherited move of `E` may mention them. |
| `seen` | Every branch sets `y.seen = x.seen ∪ B ∪ l.names`. The update does not insert the whole learnt set `N`. |
| `priv` | Tokens at these keys are hidden in the part shown. Lock cells of copied external entries are shown held. |

Use `Env.rest M sem E G hid Rs F` or `Env.lazy M sem E G hid Rs F`
in `SSA.V93091d3d.SC.Pool`. Thread marks require `F x.env`.
Publications are unmarked. Inherited moves preserve the rest pool.
The outer `Env.late` can bind before taking a rest move. Its middle
state displays a compatible interim part and stores the successor.
Its next **observer** move is quiet and unmarked.

`Env.Named.rest` and `Env.Named.lazy` require W1, persistence of all
actions, machine equivariance, no invention, permutation stability of
the semantics, namedness of `E` at `G` and stability of `Rs` and `F`
under permutations fixing `G`. The extra hypothesis equates
`hid (π • q)` with `(hid q).map π.toEmbedding` for those permutations.
The [liberal client][clients] uses `fun q => q.free` over the
[liberal observer][liberal]. A continuation can use a stand-in in
`free` even if it is absent from `wait`. The guard blocks the rest
from exposing it on a label while it remains free. Both confinement
theorems need none of these laws. They protect `wait`, including
the saved successor's waiting set at a middle state.

## First disclosure across a run

Krishnaswami's `LzSt.seen_subset` and `LzBd.one_not_seen` explain the
local test. For each replacement `u` at a label, both `one` and `more`
require `u ∈ l.given` and a finite support of the current state omitting
`u`. By `MvLbl.given_subset_names`, the current label mentions `u`.
Every such support contains `seen`. Being unseen alone is
insufficient.

A binding swaps the stand-in and its replacement throughout the
state, including `seen` and earlier binding pairs. Silmaril's
`LzSt.history` takes the union of `seen` with **both coordinates** of
the recorded pairs. The new pair saves the two literal names moved
by the swap. This history can only grow.

`Env.lazy_history` includes the made and label names in the successor's
history. `Env.reach_lazy_history` carries it through a finite system run.
`Env.fresh_after_move` excludes those names as targets at any later
binding, even after other bindings at the later label. This is a
necessary condition and leaves the observer free to decline a binding.

## Exact comparison with the historical observer

`LzSt.forget` drops `seen`. The displayed part stays the same.
`LzSt.fresh_iff` characterizes the new freshness witness by historical
freshness **and** absence from `seen`. `LzBd.forget` projects every
binding chain. In [`firstDisclosure`][examples], the old state can
bind 1 to 4. Remembering 4 blocks every such chain at the same label.
These are supplied states.

The note also observes that `resume` can now choose a tree using a
remembered name. With empty `hid`, `Env.rest_iff` characterizes a
revised permission by a historical permission at **`G ∪ x.seen`**
and the exact update of `y.seen`. The reason is that `resume`
quantifies over supports containing `G`. A support of the revised
state is precisely a support of the erased state containing `seen`.
When `x.seen ⊆ G`, the same `G` works.

In [`resumeSeen`][examples], `G = {0}`, `seen = {0, 4}` and the
continuation returns the name 4. Its label mentions 0 and its fresh
stand-in is 1. `historicalRefusal` rules out the erased move at the
original `G`. `hiddenReply` blocks the revised move when 0 is hidden.
With empty `hid`, `enabledReply` and `lazyReply` consume a real outbox
result beside a fitting standard SC pool. They check one move from
the specified outbox, including freshness and the fit after the move.
`initializedReply` reaches the successor by returning and then taking
the result. It proves `Start` at known names `{0, 4}` with an empty
table and a one-thread pool. This start already remembers 4.

## Boundary at this pin

The comparison is local to a permission. The historical fixed set
can vary from move to move. The new label restriction does not
establish that a real execution meets it. In particular,
`PrivExt` in `LzThr.own` need not describe the entry used by the step.

Section 4.15 leaves the split of `own`, partial equivariance (PE),
the simulations (S3), (S5) and (S6), and the divergence argument
open. The preceding (F0) result handles infinitely marked runs in
which the root leaves the pool. The case where it stays and general
pool uniformity (`Unif`) remain open at this revision. The comparison
does not remove `hU` or formalize the note's full two-read scenario.

The [twelfth pass](krishnaswami-pool-lazy-back.md) splits the own steps,
records parked tokens and proves two cases of the backward simulation.

## Source and checks

The [five-path inventory][delta] records each file at
`1eb1e67f1527e94652b69e5cc936b85c4a3e0011`, the notes-only
`baa0304da764748a1e5748de2b686877bfcee99d` and `93091d3d`.
The earlier `PoolLazy` is byte-identical to that at
`dc3d317947fdbd82d63c40be66322a379f4c297c`.
The [name table][names] maps 37 versioned and 10 reused declarations,
plus 20 constructors, projections and recursors. The narrow import is
`Silmaril.SSA.KrishnaswamiPoolLazySeen.Thread.PoolLazy.Thms`.
All 177 imported SSA files and the three build inputs are unchanged.
The map, held-cell, table and permutation helpers retain
their historical owners.

The [checker][check] compares restored declaration scripts and
[compiler exports][audit]. The latter include universes, binder kinds,
constructor types, record projections, recursor rules and definition
and instance values, including both environment predicates. The check
maps dependency names and the two spellings of finite-set union,
contracts three lifted proof applications and compares their types.
For split theorems it compares scripts and signatures, then checks
the public references and private owners in both import orders.
The [joint replay][replay] checks private dependencies and axioms.

```bash
set -eu
m=Silmaril.SSA.KrishnaswamiPoolLazySeen.Thms
t=tests/ssa/lazy-seen
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "$t/Examples.lean" | xargs)
make check CHECK_TARGETS="+$m $deps"
python3 "$t/check_source.py"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 1 KrishnaswamiPoolLazySeen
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

The default check uses fingerprints from the pinned source and compiler.
For direct comparison, set `SSA_SOURCE` to a local Git store with the
four revisions and the pinned Lean project. In its `lean` directory,
run `lake build +SSA.SC.Thread.PoolLazy` with Lean 4.34.0. Then run
`python3 tests/ssa/lazy-seen/check_source.py "$SSA_SOURCE"` in Silmaril.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[old]: krishnaswami-unif-prefix.md
[liberal]: krishnaswami-pool-liberal.md
[defs]: ../../../Silmaril/SSA/KrishnaswamiPoolLazySeen/Thread/PoolLazy/Defs.lean
[thms]: ../../../Silmaril/SSA/KrishnaswamiPoolLazySeen/Thread/PoolLazy/Thms.lean
[compare]: ../../../Silmaril/SSA/KrishnaswamiPoolLazySeen/Comparison/Thms.lean
[examples]: ../../../tests/ssa/lazy-seen/Examples.lean
[clients]: ../../../tests/ssa/lazy-seen/Clients.lean
[delta]: delta-pool-lazy-seen.tsv
[names]: pool-lazy-seen-names.tsv
[check]: ../../../tests/ssa/lazy-seen/check_source.py
[audit]: ../../../tests/ssa/lazy-seen/Audit.lean
[replay]: ../../../tests/ssa/lazy-seen/Replay.lean
