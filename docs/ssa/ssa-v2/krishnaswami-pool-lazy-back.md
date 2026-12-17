# When can a lazy run be read back beside a liberal observer?

[Neel Krishnaswami][notice] gives a relation between the two runs and
proves that two kinds of moves leave the target state unchanged.
His infinite-run theorem is **conditional on simulating every step
and move**. Pool uniformity remains open at this pin.

This release covers *ssa-v2*, `notes/concurrent/refinement.md` §4.15, twelfth
pass, and four files in `lean/SSA/SC/Thread/` at
`2a3fbcd13e38ad185ed8acbcb285670799c42afa` (2026-12-17).
Krishnaswami wrote the statements and credits model assistance on
the proofs. Silmaril supplies the module split, [clients][clients],
[examples][examples] and checks. All [eleventh-pass names][seen]
remain available.

```lean
module
import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thms

#check SSA.V93091d3d.SC.Pool.LzPub.gone
#check SSA.V2a3fbcd1.SC.Pool.OwnKind
#check SSA.V2a3fbcd1.SC.Pool.back_pub
#check SSA.V2a3fbcd1.SC.Pool.back_inf_of
```

For narrower imports use `Silmaril.SSA.KrishnaswamiPoolLazyBack.Thread.<stem>.Thms`.
The [name map][names] gives each declaration's original and public names.

| Stem | What it provides |
| --- | --- |
| [PoolLazy][lazy] | The revised observer, including namedness and confinement |
| [PoolLazyBack][relation] | The instrumented system, relation and two propositions to prove |
| [PoolLazyBackPub][pub] | The second move of a binding and the publication of a private copy |
| [PoolLazyBackRun][run] | Instrumentation of a marked run and conditional transfer |

## What is parked?

`LzSt.park` records tokens also kept in the rest slot. It starts
empty, is renamed by permutations and bindings, and contributes
to support. An inherited move preserves it. `LzThr.out` may release
a lock only if it is absent from the own table.

For `LzThr.own`, `OwnKind` specifies both the table and the
additional token. The step joins that token to the rest slot and
to `park`. Every support of the original pool must cover the table
and the token's support. The shown tokens must stay the same.

| Kind | Table and token |
| --- | --- |
| `plain` | Unchanged table, empty token |
| `deferRel` | Insert a held lock for the pending release, empty token |
| `deferStop` | Insert a running thread for the pending stop, park its run token |
| `destroy` | Free private copy, park the full cell as held |
| `join`, `detach` | Stopped copy for join, either status for detach, park the handle |

The independent `tableExtension` client recovers the old `PrivExt`
condition. The new `LzPub` has only `rel` and `stop`. A stop
extracts the run token from the slot and the record, and requires
`stripTok P p = p` for the stopped part. When the external thread
entry is absent, `EAct.gone` is still possible. The join equations
and this guard imply `p = emp` by `part_emp_of_gone`.

**Why keep the guard?** In `hiddenHandle`, a handle at 1 composes
with a run token at 0. Hiding key 1 leaves exactly the run token.
All other premises of the cancellation lemma hold, yet the handle
is nonempty. This is an example in the standard token algebra.
It makes no claim about a reachable stop.

## What the relation compares

The source is a pool beside `Env.lazyOf`, the lazy observer over the
[liberal observer][liberal]. Its hidden set is the liberal state's
`free`. Neither layer marks its own thread steps here. Inherited
marks are possible. The target runs the rest beside the liberal
observer, whose pool now also contains the source threads.

- `BkGh` records the pool's new table keys `Pc` and their family
  roots. `BkStep` updates it by the difference of the table domains.
  Environment moves preserve it. `Sys.Inf.bk` lifts an infinitely
  marked run from **any** ghost. In `markedRun` a fitting standard
  SC return thread need never be scheduled as the observer repeatedly
  makes a marked quiet move.
- `lzOf` reads the saved successor of a middle state. In `PrAt bs x`,
  `bs = pre ++ x.bound`. Each future pair starts in `wait` and
  ends outside `seen`. Future second coordinates are distinct.
  `bdPerm pre` applies the last swap first. `Proph.fix_smul` fixes
  anything supported by seen names outside the waiting set.
- `BackPool` and `BackTbl` rename the rest, remove parked tokens and
  account for stopped copies with no external entry. `BackLib`
  combines the old and source threads using the result map `fz`.
  `BackInv` constrains products, support, disjointness, copies and
  the families of tokens. `LzBack` also requires heap compatibility,
  a bound on the target's known names and target fit.

## Proved cases and remaining premises

`back_move_inr` proves the second observer move from a middle state
is unmarked and preserves the relation to the same target. It needs
`ValSwap own` and `own h ⊆ supp h`. For a release or stop,
`back_pub` also takes W1, monotonicity of ownership under joins,
source fit, the publication and pool move, label exclusion from
`wait` and `free`, and successor prophecy. The target stays put.

The **independent** `publicationProphecy` client proves that these
publication labels mention only names in the preceding `seen`
when it supports the own pool. Waiting names and bindings are
unchanged. The `publish` client discharges successor prophecy for
this case from `LzBack`.

`BackStepOk` and `BackMoveOk` are propositions. The latter asks
for a marked target move between two finite runs on every marked
source move. The former asks for a finite target run. The
`transfer` client applies `back_inf_of` with both premises,
an instrumented sequence with arbitrarily late marks, empty
outboxes, safe model actions and `PrAt` at every index, and a
related initial target. The conclusion is an infinitely marked
target run. There is no scheduler fairness premise.

The author leaves the cases requiring target transitions, prophecy
for a whole sequence, ownership facts, partial equivariance, the
connection with (S5) and the divergence argument open at this
revision. In particular, a binding can introduce a name outside
the *preceding* known set, so preservation of `seenD` at a binding
needs attention. The two proved cases do not discharge `hU`.

In the [thirteenth pass](krishnaswami-pool-lazy-back13.md), Krishnaswami
proves the sequence prediction, binding on the relation, the heap
equation and the model-action case under revised invariants.

An [independent sequence theorem](lazy-prophecy.md) constructs the
prophecy from empty outboxes and separation of waiting and recorded
names at entry. It includes a fitting example where separation fails.

## Reproduce the checks

The [nine-path delta][delta] is relative to parent
`75aa59107120adcbee0f0e0c519e08f731ad7f66`. The four modules'
dependencies are unchanged from `93091d3d`. The [checker][check]
compares 88 declaration scripts, including two private lemmas and
eight reused helpers. Its [compiler export][audit] checks 177
signatures, including constructors, recursors and projections,
and compares definition and instance values. It normalizes
dependency and union spellings, contracts three lifted proof-field
applications and checks ten generated auxiliaries. Split theorems
are checked by scripts, signatures and 51 public proof references.
The [joint replay][replay] checks owners and axioms in both orders.

```bash
set -eu
m=Silmaril.SSA.KrishnaswamiPoolLazyBack.Thms
t=tests/ssa/lazy-back
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "$t/Examples.lean" | xargs)
make check CHECK_TARGETS="+$m $deps"
python3 "$t/check_source.py"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 4 KrishnaswamiPoolLazyBack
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

The default check uses pinned fingerprints. For direct comparison,
set `SSA_SOURCE` to a local Git store with all three pins and the
author project at `2a3fbcd1`. In its `lean` directory, run
`lake build +SSA.SC.Thread.PoolLazyBackPub +SSA.SC.Thread.PoolLazyBackRun`
with Lean 4.34.0. In Silmaril run
`python3 tests/ssa/lazy-back/check_source.py "$SSA_SOURCE"`.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[seen]: krishnaswami-pool-lazy-seen.md
[liberal]: krishnaswami-pool-liberal.md
[lazy]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyBack/Thread/PoolLazy/Thms.lean
[relation]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyBack/Thread/PoolLazyBack/Defs.lean
[pub]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyBack/Thread/PoolLazyBackPub/Thms.lean
[run]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyBack/Thread/PoolLazyBackRun/Thms.lean
[clients]: ../../../tests/ssa/lazy-back/Clients.lean
[examples]: ../../../tests/ssa/lazy-back/Examples.lean
[delta]: delta-pool-lazy-back.tsv
[names]: pool-lazy-back-names.tsv
[check]: ../../../tests/ssa/lazy-back/check_source.py
[audit]: ../../../tests/ssa/lazy-back/Audit.lean
[replay]: ../../../tests/ssa/lazy-back/Replay.lean
