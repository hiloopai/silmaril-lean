# Can an observer forget the extra names it reserves?

Yes, for the **existence of infinitely many marked moves** at the same
known start. The names in later states may change.

[Neel Krishnaswami][notice] proposed the tight observer and both simulations
in *ssa-v2* at `710257e12e8dac0ef061768bb347ce4983dafd56`,
`notes/concurrent/refinement.md`, §4.15, line 5278. He left the two
lemmas open at that revision. The [manifest][manifest] identifies the
note by digest. The pool semantics and [D4 renaming lemmas][d4] are his.
Silmaril supplies independent proofs and a counterexample to literal
replay. It leaves the author’s environments and the loop uniformity
question unchanged.

Krishnaswami subsequently supplied his own proofs in
`lean/SSA/SC/Thread/PoolTight.lean` at
`5da8f37b4476efb6f8698b5d7f752c82c8b15273` (SHA-256
`be65f44211ca6581d2d937e216dfb888f5e70b9733a46e11c256b1790d66d146`).
This independent API calls the observer `E.tightened` to keep his
`E.tight` name free. The forward proof here needs only the learning
condition. The reverse proof maintains the additional inclusion
`π D ⊆ D′` and requires it at related states.

## What changes in a move

Import [`Silmaril.SSA.PoolTight.Thms`][api]. Names below are in
`SSA.Pool`. By [definition][defs], `E.tightened` has the same states
and parts as `E`. Each original observer move with made set `B` and
learnt set `N₀` appears with learnt set `B`. Its label, mark and
successor are unchanged. The original `N₀` is existential and can vary
between moves. The [scheduler][scheduler] still adds the support of the
fitting world, and pool steps still learn their usual sets.

- `Env.Named.tightened` and `Known.tightened` preserve naming and the initial
  supports.
- [`Tight.project`][project] needs only `B ⊆ N₀` on observer moves.
  The tight reservation stays a subset of the original one. Each
  transition keeps the same pool and observer state.
- [`Tight.restore`][restore] uses `E.Named G`, machine equivariance,
  equivariance of formula satisfaction and W1. In `Tight.Related G u v`,
  the tight state `u` is known, its reservation contains `G`, and a
  finite permutation fixing `G` sends its pool and observer to those of
  `v` and its reservation into that of `v`.
- `Tight.infs_iff` starts both systems at exactly `(D, σ, q)` using
  `Known E D σ q` and the same machine, formula and W1 hypotheses.
  Neither safety nor `NoInvent` is required.

In the reverse direction an old reservation of the original observer
could prevent a fresh allocation. At each transition,
`Sys.exists_perm_into` sends newly known tight names outside the
current original reservation. Its complement is infinite. Agreement
on the old tight reservation preserves the current renamed state by
`Sys.Renames.act_congr`. All made names enter the tight successor’s
reservation, so freshness holds on the original side as well.
Both proofs copy the Boolean mark. The public `Sys.Sim` contract
requires a true mark to stay true.

## Why the sequence can change

In the [standard-heap client][client] the observer records the name it
makes at a marked quiet move. It also reserves a second name distinct
from the new name and from the root, 0. The tight observer can make
1, 2, 3, … in order. The original observer must reserve some `k ≥ 2`
on its first move. Its knowledge grows, so it cannot make `k` when that
turn arrives. `noLiteralReplay` rules out **every** choice of reservations
for that sequence of adjacent moves. Yet `infinitelyMarked` obtains a
run of the original observer from the same start by `Tight.infs_iff`.

The reverse simulation can revise the permutation between transitions.
It gives no single permutation for an entire infinite run, prescribed
endpoint or conclusion about the other stages of §4.15.

## Verification

```sh
m=Silmaril.SSA.PoolTight.Thms
t=tests/ssa/pool-tight/Replay
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "$t.lean" | xargs)
make check CHECK_TARGETS="$deps"
lake env leanchecker --fresh "$m"
(
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  mkdir -p "$tmp/tests/ssa/pool-tight"
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  lake env lean -DautoImplicit=false -DwarningAsError=true -o "$tmp/$t.olean" "$t.lean"
  lake env leanchecker --fresh 'tests.ssa.«pool-tight».Replay'
)
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[manifest]: ../../../docs/ssa/ssa-v2/delta-unif-counting.tsv
[d4]: ../../../docs/ssa/ssa-v2/krishnaswami-rename-run.md
[scheduler]: ../Krishnaswami/Thread/PoolEnv/Defs.lean
[defs]: Defs.lean
[api]: Thms.lean
[project]: ../../Proofs/SSA/PoolTight/Projection.lean
[restore]: ../../Proofs/SSA/PoolTight/Restore.lean
[client]: ../../../tests/ssa/pool-tight/Replay.lean
