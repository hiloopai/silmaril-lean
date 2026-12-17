# Which liberal joins survive a detach?

**The formula-support guard in (S5) is not preserved in general.**
It can fail after a pool step or after a marked inherited move.
Allowing empty-only formulas repairs both branches. A weaker semantic
test also works. Both proofs separate the two pools' thread, result
and run-token IDs.

[Neel Krishnaswami][notice] proposed the guards in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, lines 5476 and 5525 at
`710257e12e8dac0ef061768bb347ce4983dafd56`. His [released results][port]
include `LibJoinX`, `libJoinX_step` and `transfer_move`. The latter
takes a move beside the merged pool as a premise. The [new API][api]
constructs that move. Its guard variants, proofs and examples are
independent Silmaril work. No author declaration or observer permission
is changed.

## Choose a guard

[`Guarded`][defs] requires the released `LibJoinX`, disjoint
`slotIds` and a test on each public orphan. The run token comes from
the fitting **merged whole before renaming**. Its key is outside
`priv` and has no thread entry in the outside table. At that key the
merged table also has no entry. `public_run` identifies the same
token and formula in the displayed whole.

| Test on the formula | What survives |
| --- | --- |
| `Fresh (priv ∪ free)` | Use `step` and `inherited` if the test also holds on public running entries with empty-only formulas. This extra check concerns the current table. |
| `FreshOrEmpty sem (priv ∪ free)` | Require freshness unless every admitted part equals `emp`. Both rules preserve this test without the extra entry check. |
| `ReflectsEmpty sem priv` | Every admitted part that strips to `emp` was already `emp`. Both rules preserve this test even without `TokNamed`. |

Under `TokNamed`, either syntactic test implies full visibility of
every payload after stripping, hence reflection of emptiness.
`of_fresh` lets a client start with the original test and keep the
weaker one. `orphan_step` and `orphan_move` explain the exception.
Each orphan afterwards was already an orphan with the **same** formula
or had a running entry admitting only empty parts. Only detach can
expose the latter token.

For the pool step the hypotheses are Krishnaswami's world law
`W1`, machine equivariance and `NoInvent`, equivariance of the
interpretation, and `E.Named G`. The inherited move needs just
interpretation equivariance and `E.Named G` in addition to the
relation and guard conditions. Use `TokNamed` to justify the
syntactic tests in the inherited rule. Each theorem gives a successor
merge and renaming. The target actually moves with the **same mark**
for both `BsEnv.env` and `BsEnv.take`.

```lean
module
import Silmaril.SSA.GuardedLiberalJoin.Thms

open SSA.GuardedLiberalJoin

#check step_freshOrEmpty
#check inherited_freshOrEmpty
#check inherited_reflectsEmpty
#check gone_iff
#check apart_iff
```

## Two obstructions

**Detach.** In the [public witness][detach], public key 1 has a running
entry and a run token. Its formula names private key 0. The heap machine
and formula syntax are standard. The interpretation is deliberately
different from `Std.Fml.sem` and gives **every** formula the singleton
`{emp}`. It is inhabited, equivariant and satisfies `TokNamed`.
Initially there are no orphans. Give the handle of 1 to the thread or
to the base observer. Either can detach. The entry disappears while
the token keeps its formula. `orphan_after` uses only the original
`LibJoin` to force this orphan in **any** related successor. Even
allowing a step to match a marked move cannot restore freshness.

The [clients][clients] match those same transitions with the repaired
tests. With no private keys they give paths from ordinary
`LibSt.start`, including a detach followed by a return that publishes
the result. The negative instances reserve key 0 in an empty old
pool. They test a statement about all related states. No reachability
from a plain start or failure of detach preservation under the
standard interpretation is claimed for them.

**Result collection.** Disjointness of the two token maps already
follows from `LibJoin.mg.tok`. By `apart_iff` the extra requirement
is that neither side has a token slot at a thread or result key of
the other side. This is an explicit reading of the proposed ID
separation. A thread key can become a result key on return.

The [collection client][collection] tests the weaker reading under
**standard** semantics. The old pool has a pending result at 1 with
no token. The base observer accepts it only with `none`. If the
outside pool holds a token at 1, the merged label carries `some`.
All formulas pass the support test, the token domains are disjoint,
and an inherited take is enabled. The target can neither step nor
move. Without the crossed token the same take is matched. The test
starts with a pending old result and makes no claim about its origin.

## Why the stop matches

The [earlier counterexample][earlier] loses a private handle at a stop.
Here the [table proof][retable] frames the auxiliary action with the
old pool's other slots. When the auxiliary table accepts a deposit
but the displayed table has no entry, cancellation shows that the
**stripped** deposit equals `emp`. Reflection gives actual emptiness.
`gone_iff` proves this is necessary and sufficient for the missing
entry with those resource equations and that residual part. It does
not characterize all possible matches. The [move proof][carry] also
handles a quiet take by collecting the old result at the merged pool.

`move_cases` separates inherited moves from `LbThr` for arbitrary
marking. The steps and inherited permissions are independent of the
marking predicate. `LibJoinX` still uses the original unmarked
wrapper in its known-state clause. Both branches here leave the
private and free sets fixed. There is no simulation claim for
`LbThr.out` or `LbThr.own`, growing private sets, general runs,
divergence or full `Unif`.

## Reproduce

From the repository root in Bash, use the pinned Lean environment.
The [audit][audit] checks owners, public proof references, hidden
bodies and transitive axioms, and replays the closure in a fresh
kernel in both orders with [the counting edition][counting].

```bash
set -eu
m=Silmaril.SSA.GuardedLiberalJoin.Detach.Thms
p=Silmaril.SSA.KrishnaswamiUnifCounting.Thms
t=tests/ssa/guarded-liberal-join
make check CHECK_TARGETS="+$m +$p"
lake env leanchecker --fresh "$m"
(
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  mkdir -p "$tmp/$t"
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  flags=(-DautoImplicit=false -DwarningAsError=true)
  for client in Clients Collection; do
    lake env lean "${flags[@]}" -o "$tmp/$t/$client.olean" "$t/$client.lean"
    for side in i a; do
      sed "/^import Silmaril.SSA.GuardedLiberalJoin\./${side} import $p" "$t/$client.lean" >"$tmp/Order.lean"
      lake env lean "${flags[@]}" "$tmp/Order.lean"
    done
    lake env leanchecker --fresh "tests.ssa.«guarded-liberal-join».$client"
  done
  lake env lean "${flags[@]}" --run "$t/Audit.lean"
)
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[port]: ../../../docs/ssa/ssa-v2/krishnaswami-liberal-join.md
[counting]: ../../../docs/ssa/ssa-v2/krishnaswami-unif-counting.md
[earlier]: ../../../docs/ssa/ssa-v2/liberal-join-counterexample.md
[defs]: ../../../Silmaril/SSA/GuardedLiberalJoin/Defs.lean
[api]: ../../../Silmaril/SSA/GuardedLiberalJoin/Thms.lean
[detach]: ../../../Silmaril/SSA/GuardedLiberalJoin/Detach/Thms.lean
[retable]: ../../../Silmaril/Proofs/SSA/GuardedLiberalJoin/Retable.lean
[carry]: ../../../Silmaril/Proofs/SSA/GuardedLiberalJoin/Carry.lean
[clients]: Clients.lean
[collection]: Collection.lean
[audit]: Audit.lean
