# Substitution and closed observations on SC runs

If two well-typed fillings agree on open pool runs, every program
typed at those holes gives the same scheduler results, possible
divergence and possible deadlock. **The typings are on runs for both
the program and the fillings.** Threadwise safety is unnecessary.

These are [Neel Krishnaswami’s][credit] proofs of (P4) and (P6) in
*ssa-v2*, `notes/concurrent/refinement.md` §§4.6, 4.13 (R8) and
4.15 (rows 6–7), at `990f4482dfe327f5a27021e26ae4f34469b577f9`.
They use his [closed scheduler theorems](krishnaswami-closed-runs.md).

For equations derived in the standard heap calculus, see
[Krishnaswami’s standard theorem and the release index](krishnaswami-closed-order.md)
and the [independent region and label corollaries](standard-closed-runs.md).

## Choose an entry point

Import [`Thread.PoolAdequacyR.Thms`][closed]. In
`SSA.V4b3f8f5b.SC.Pool`, start at the row matching your evidence.

| Evidence | Result |
| --- | --- |
| `Fill.HasRuns` and a [`HoledRuns`][grammar] derivation | [`HoledRuns.valid`][subst] gives both declared posts after substitution. |
| Typed fillings and `Fill.LeR` or `Fill.EquivR` | `HoledRuns.leR` or `.equivR` compares the substituted pools, even for programs whose principal may stop. |
| A return order at a fitting named start | `LeR.exitsTo_closed_runs`, `.diverges_closed_runs` and `.blocked_closed_runs` transfer each possible observation separately. |
| A return order with initially empty tokens | `LeRet.out_closed_runs` gives fault-free inclusion. `.outPlus_closed_runs` includes possible deadlock. `EquivRet.outPlus_closed_runs` gives equality and excludes faults. |
| Pointwise order or equality at the hole types | `Fill.ctxLeR_runs` or `Fill.ctxEqR_runs` quantifies over all [closing tests][tests]. `Fill.CtxEqRuns.out_eq` projects ordinary outcomes. |

Substitution uses W1, persistent base actions, machine equivariance,
no invention of names and equivariance of formula satisfaction.
The filling support must be known. Closed tests start with empty
tokens, a non-stopping main and a joining world frame. The known set
covers both worlds. An exit binds private names in the returned
value and final world. I0 excludes an empty success set for a base
action. Only the comparison that includes deadlock needs it.
Children can stop and the pool can still deadlock.

The definition `Fill.CtxEqRuns` asks for equality of extended
outcomes. Fault freedom follows separately from run validity.
`SSA.V4b3f8f5b.Machine.out_eq_map_outPlus` drops just the deadlock
marker, preserving faults and divergence.

## Which programs can test a filling?

The operators are a constant tree, a hole, sequencing, fork, loop
and consequence. A filling accepts every supported argument and
admissible part, satisfies the hole’s return post and cannot stop
its principal. Both the [earlier Silmaril grammar](run-contexts.md)
and the author grammar use this filling type. Their constructors differ.

| Post required to grow with known names | Krishnaswami | Silmaril |
| --- | --- | --- |
| Intermediate return and final stop at a bind | Neither | Both |
| Loop invariant and loop exit | Both | Invariant only |

For a threadwise program, `Holed.holedRuns` takes growing upper
bounds for both posts. Thus `Fill.CtxEqRuns.holed` tests a
threadwise closing program without threadwise typings of the
fillings. To obtain the [earlier contextual relation][old] itself,
supply those typings to `.ctxEqR` or `.ctxLeR`.

## Public client

```lean
module
import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR.Thms
import Silmaril.SSA.RunCong.Holed.Defs

example : @SSA.V4b3f8f5b.SC.Pool.Fill.HasRuns = @SSA.Pool.Fill.HasRuns := rfl
#check SSA.V4b3f8f5b.SC.Pool.Fill.ctxEqR_runs
```

The [heap client][client] applies closed adequacy to N6, a fork
followed by a join. No threadwise post works for the hypothetical
read after the join. The actual runs have the same fault-free
observations as immediate return in every compatible frame.

In `lean/SSA/SC/Thread/`, `PoolHoles` and `PoolHolesR` are
unchanged from `e04d168ec2635047a28e811ac3a9ae083c458cab`.
The [two-file delta][delta] adds 22 public declarations, a private
setup lemma and new proofs of the two stage 1 extended-outcome
theorems. The client checks all 24 public owners. Silmaril adapted
the layout and identifiers and added the client on 17 December 2026.
`HoledRev`, `Fill.HasRev` and `SafeRetRev` identify the shared
threadwise predicates. The earlier imports and their proofs remain available.

```sh
m=Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR.Thms
s=Silmaril.SSA
make check CHECK_TARGETS="+$m +$s.RunCong.Closed.Examples.Thms +$s.RunCong.Holed.Defs +$s.KrishnaswamiOpSpecs.Std.ModelBlock.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/ClosedContexts.lean
lake env leanchecker --fresh "$m"
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[grammar]: ../../../../Silmaril/SSA/KrishnaswamiClosedRuns/Thread/PoolHolesRuns/Defs.lean
[subst]: ../../../../Silmaril/SSA/KrishnaswamiClosedRuns/Thread/PoolHolesRuns/Thms.lean
[tests]: ../../../../Silmaril/SSA/KrishnaswamiClosedRuns/Thread/PoolAdequacyR/Defs.lean
[closed]: ../../../../Silmaril/SSA/KrishnaswamiClosedRuns/Thread/PoolAdequacyR/Thms.lean
[old]: ../krishnaswami-pool-contexts.md
[delta]: ../delta-closed-contexts.tsv
[client]: ../../../../tests/ssa/krishnaswami/ClosedContexts.lean
