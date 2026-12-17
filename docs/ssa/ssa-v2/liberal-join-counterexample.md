# A liberal observer can hide a handle lost at a stop

**The unguarded `LibJoinOk` fails on the standard SC heap.** For each
choice of mark, [`not_libJoinOk`][api] gives a specific named observer
for which the released proposition is false. The failing clause asks
the merged pool to match a move of the liberal observer.

[Neel Krishnaswami][notice] states the [original proposition][original]
in *ssa-v2* at `2e3b0cdc`. He gives this counterexample in prose at
`6807f84994b3fcea242231f64cc8f6ebc6d1246e`, in
`notes/concurrent/refinement.md` §4.15 (S5, second half) and at the
end of `lean/SSA/SC/Thread/PoolLiberalJoinOk.lean`. That revision
retains the same `LibMg`, `LibJoin` and `LibJoinOk` statements.
Silmaril independently formalizes the example, chooses standard
formulas and an equivariant observer, and proves the reachability
boundary. The theorem uses the original declaration directly.

```lean
module
import Silmaril.SSA.LiberalJoinCounterexample.Thms

open SSA.LiberalJoinCounterexample

example : ¬ SSA.V2e3b0cdc.SC.Pool.LibJoinOk M sem (observer true) ∅ :=
  not_libJoinOk true

#check related
#check source_move
#check no_matching_step
#check hidden_handle
#check unreachable
```

## Two tables for one stop

In the [witness][defs], the outside pool is empty. The liberal
observer's inner pool is also the merged pool. It has a thread at 0
with a running entry, a run token and an empty resource part. Key 0
is private. Key 1 has a run token but no table entry. This is allowed
by `Tbl.Agree`. The formula of 1 requires the handle of 0.

| Resource | Before the stop | After the stop on the liberal side |
| --- | --- | --- |
| Base observer's part | Handle of 0 and run token of 1 | Empty |
| Inner pool's product with that part | Handle of 0 and run tokens of 0 and 1 | Run token of 0 |
| Part shown to the outside pool | Run token of 1 | Empty |

The [resource proofs][resources] give both initial fitting wholes and
the fit after the source move. The [relation proof][relation] uses
the identity permutation and known domain `{0,1}`. The base observer
stores the two keys in its state, so it needs no permanent names.
From that state its only permission is to stop 1 with the handle of
0 and enter the terminal state.

[The move proof][move] distinguishes three checks.

1. For `BsEnv.env`, `MvOk` asks for **some** table. Put a running
   entry for 1 in an auxiliary table. Then `EAct.stop` consumes the
   run token and deposits the handle.
2. The actual outside table has no entry for 1. Its `EAct.gone`
   consumes just the run token. The private handle has already been
   stripped from the displayed part.
3. The actual merged table also has no entry for 1. Here the base
   part still includes the handle. Consuming only the run token
   cannot leave the empty part that the base observer requires.
   There is no other target observer move.

For a marked move this exhausts the alternatives. For an unmarked
move the target may also take a pool step. The child can return, but
**every** pool step leaves the base observer at `some (0, 1)`. The
required successor is at `none`, which every renaming fixes. Thus
no step can yield a related successor.

## Which hypotheses hold?

- The complete `LibJoin` holds. So do the extra `freeX` and
  `privIds` clauses of Krishnaswami's `LibJoinX` at `6807f849`.
  [The clients][clients] check these clauses, the model laws of
  `libJoinX_step`, and `TokNamed`. That theorem takes a **source pool
  step**. The counterexample uses a **base observer move**. It also
  lacks the actual merged move required by `transfer_move`.
- Both proposed exclusions at that pin reject the witness.
  `orphaned`, `payload` and `hidden_handle` show that the public
  orphan's formula has private key 0 in its support and admits a
  payload with a handle at 0. The free set is empty. Stripping the
  private keys changes this stop payload. No sufficiency or
  preservation theorem for either proposed exclusion follows here.
- [`unreachable`][start] rules out this source from any plain
  `LibSt.start` of the example. Its inner pool would stay empty.
  The original proposition quantifies over **all related states**.
  Reachability from a larger stage is open in this example.

The two instantiations refute a universal unguarded claim. They
give no denial for every observer, for a guarded join, for the
pool-step or bottom cases, or for full `Unif`.

## Reproduce

[The audit][audit] checks the original proposition's owner, public
proof references, hidden implementations and transitive axioms. It
replays the proof closure in a fresh kernel with both orders of the
two public headers. Run from the repository root in Bash.

```bash
set -eu
m=Silmaril.SSA.LiberalJoinCounterexample.Thms
p=Silmaril.SSA.KrishnaswamiLazyBackStart.Thms
t=tests/ssa/liberal-join-counterexample
make check CHECK_TARGETS="+$m +$p"
lake env leanchecker --fresh "$m"
(
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  mkdir -p "$tmp/$t"
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  flags=(-DautoImplicit=false -DwarningAsError=true)
  lake env lean "${flags[@]}" -o "$tmp/$t/Clients.olean" "$t/Clients.lean"
  for side in i a; do
    sed "/^import $m$/${side} import $p" "$t/Clients.lean" >"$tmp/Order.lean"
    lake env lean "${flags[@]}" "$tmp/Order.lean"
  done
  lake env lean "${flags[@]}" --run "$t/Audit.lean"
  lake env leanchecker --fresh 'tests.ssa.«liberal-join-counterexample».Clients'
)
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[original]: ../../../Silmaril/SSA/KrishnaswamiLazyBackStart/Thread/PoolLiberalJoin/Defs.lean
[api]: ../../../Silmaril/SSA/LiberalJoinCounterexample/Thms.lean
[defs]: ../../../Silmaril/SSA/LiberalJoinCounterexample/Defs.lean
[resources]: ../../../Silmaril/Proofs/SSA/LiberalJoinCounterexample/Resources.lean
[relation]: ../../../Silmaril/Proofs/SSA/LiberalJoinCounterexample/Relation.lean
[move]: ../../../Silmaril/Proofs/SSA/LiberalJoinCounterexample/Stop.lean
[start]: ../../../Silmaril/Proofs/SSA/LiberalJoinCounterexample/Start.lean
[clients]: ../../../tests/ssa/liberal-join-counterexample/Clients.lean
[audit]: ../../../tests/ssa/liberal-join-counterexample/Audit.lean
