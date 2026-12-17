# Who can acquire a fresh token in an SC round?

Choose some reserved thread ids at a known pool state. Include their
future children on the same side. Until a selected thread returns,
neither side can hold a token for a table entry created by the other.
Across returns, the selected side still excludes outside keys in every
valid standard round. An arbitrary untyped pool needs an additional
condition, even on the standard heap.

[Neel Krishnaswami][notice] proposed these invariants in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, third reading, at
`6c4d10a5469c7167da77163bcb62081540d55578`. The [proofs and example][api]
here are independent Silmaril work using his SC semantics and
[token support theorem][tok] through `cd7d3314710bc0bb2a140bbb4a6c12b79718d731`.
Import `Silmaril.SSA.RoundSides.Thms`. The main results are available in
`SSA.Pool.RoundSides` and `SSA.SC.Pool.RoundSides`.

## Choose the theorem

| Claim | Hypotheses and result |
| --- | --- |
| T0, X-sym | `symmetric` takes W1, `TokNamed` (F), the initial invariant, a native path and `Admissible … true`. No selected thread deposits a result on this path. Both exclusions persist. |
| F⁺ | `FixedKeys` requires all parts satisfying the same formula to have identical token keys. `named_of_fixed` derives the key bound from F⁺ and equivariance over infinitely many names. `tokens_equal` proves equality of the entire token component for standard formulas, giving `standard_fixedKeys`. |
| X-one | `one_way` takes W1, F⁺, equivariance, the maintained invariant, a path and `Admissible … false`. The selected side excludes outside keys across results. The observer may acquire inside keys. |
| Valid singleton | `valid_round` takes W1, `NamedKeys`, F⁺, `ValidRuns`, extension of the validity reservation, `Start`, `StopOk`, initial fit and the path. `standard_round` discharges the three model laws. Neither asks for a receipt premise. |

[Start tracking][run] with `init` or `initial` given `Known` and the
inclusion of the selected ids in the reservation. Both sets of fresh
entries start empty. `tr_iff` and `reach_iff` characterize native steps
and finite reachability by existentially forgetting the record. For a
specific path, `track` computes the ids and both sets of new entries
from the actual actors. It retains deleted entries and departed ids.
Heap allocation alone adds no table entry. Use `Path.append` and
`track_append` to continue from an intermediate state.

A [key][keys] is the address of a handle, any lock share or a run token.
Knowing a pointer or naming a lock in a formula does not confer a share.
[Exclusion lemmas][exclusions] count the separate run token alongside
the stored part of a thread or result. They also cover the observer
and payloads of accessible stopped threads and free locks.

## Why the return matters

Creating a lock supplies a satisfying part. Fixed keys then constrain
every later deposit at that lock. Fork supplies a witness for the
child's **precondition**. The new handle records a **postcondition**
whose keys might already belong to the other side.

[Retained][receipt] says that for each fresh running inside thread,
the pool still has its run token or its postcondition excludes outside
keys. Fit prevents a second copy of the token. `SafeReceipt` asks for
the postcondition bound only when the observer actually takes such a
token with a result. It places no condition on receipt of an id from
the original reservation. `old_results` proves the guard when all
reachable outbox ids are reserved at the cut. In a [valid round][valid]
the outbox can contain only the original id.

The [standard counterexample][transfer] begins with a named, fitting
singleton, a donor handle and the donor's run token in the observer.

1. The observer creates lock 2 and stops donor 1 with a cell at address
   4 containing the pointer 2. Parent 0 joins and reads its own cell.
2. The parent forks child 3 with the cell and a postcondition requiring
   the whole unheld lock share. The child returns the cell into the outbox.
3. The observer receives the child's result and its token, stops 3 with the
   satisfying share and leaves the share for parent 0 to join.

`Transfer.transfer` gives a finite native path ending with key 2 in
the parent's part, with selected ids {0, 3}, inside {3} and outside {2}.
`Transfer.child_result` gives a reachable state violating `OkAt.out`
for root 0 under any postcondition. The [client][client] derives the
failure of unguarded X-one from this example.

## Comparison with the released Lean proofs

Krishnaswami subsequently proved symmetric separation in
`lean/SSA/SC/Thread/PoolSides.lean` and standard key uniqueness in
`lean/SSA/SC/Std/TokNamed.lean` at
`efc4d371f26243b144b542219110dfae3b6fc4c4`.
His `tk` and `TokSame` have the meanings of `keys` and `FixedKeys`.
His `Sides.reach` uses a condition on return trees at **all reachable
states** and produces existential extensions of the sides, with a
freshness guarantee for added ids. Here `symmetric` follows **one
recorded path** and checks actual outbox deposits. His `Body.tk_eq`
compares domains. Here `tokens_equal` also compares their contents.
The one-way induction and the untyped example are separate results.

These finite invariants provide no simultaneous renaming of payloads
or infinite marked execution. They do not discharge `hU` for full
[uniformity][uniform].

## Run the checks

```sh
make check CHECK_TARGETS="+Silmaril.SSA.RoundSides.Thms"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RoundSides
lake env leanchecker --fresh Silmaril.SSA.RoundSides.Thms
d=$(mktemp -d)
lake env lean -R tests/ssa/RoundSides -DwarningAsError=true -DautoImplicit=false \
  -o "$d/Client.olean" tests/ssa/RoundSides/Client.lean
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' sh "$d"
```

The zero counts author source topics. The audit visits every module in
both RoundSides directories, including hidden proof bodies.

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[tok]: ../krishnaswami-tok-named.md
[api]: ../../../../Silmaril/SSA/RoundSides/Thms.lean
[run]: ../../../../Silmaril/SSA/RoundSides/Run/Thms.lean
[keys]: ../../../../Silmaril/SSA/RoundSides/Keys/Defs.lean
[exclusions]: ../../../../Silmaril/SSA/RoundSides/Exclusion/Thms.lean
[receipt]: ../../../../Silmaril/SSA/RoundSides/Receipt/Defs.lean
[valid]: ../../../../Silmaril/SSA/RoundSides/Validity/Thms.lean
[transfer]: ../../../../Silmaril/SSA/RoundSides/Transfer/Thms.lean
[client]: ../../../../tests/ssa/RoundSides/Client.lean
[uniform]: krishnaswami-fix-unif-runs.md
