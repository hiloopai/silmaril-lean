# When must the lazy pool flush a lock copy?

[Neel Krishnaswami][notice] split the forward relation (S3) in
*ssa-v2* at `f590ad4c25f3d06f230ba6003979ce238038d957`.
The lazy pool may keep a free lock copy temporarily while binding a
name or matching a real move. At the end of the match it needs a
reason to retain the copy. The [two relations][defs] distinguish
those points.

This [standalone import][root] covers the affected declarations in
[eight source files][files]. It shares the [free-copy observer][shown]
and keeps earlier predicates available. This guide describes the
pinned Lean statements as of 17 December 2026.

```lean
module
import Silmaril.SSA.KrishnaswamiSplitS3.Thms

open SSA.Vf590ad4c.SC.Pool

#check FwdAtW
#check FwdAt.toFwdAtW
#check fwdStartOk
#check fwdMoveTo_of_W
```

## Which assumptions change?

Compare `lean/SSA/SC/Thread/PoolLazyFwd.lean` at
`3d458426bf8193e9c250397f91c85c21fafa2091` and `f590ad4c`.
The intervening `cded94f3` has the same Lean sources as `3d458426`.

| Requirement | Former `FwdAt` | `FwdAtW` | New `FwdAt` |
| --- | --- | --- | --- |
| Distinct predicted names (`Proph.nodup` on the second coordinates) | Required | Required | Required |
| Distinct stand-ins (`preFst` on the first coordinates) | No field | Required | Required |
| All own thread-table keys are private (`thPriv`) | No field | Required | Required |
| A reason to retain a stopped copy outside `priv` (`dirtyTh`) | Required | Such an entry is excluded | Such an entry is excluded |
| A reason to retain a free lock copy outside `priv` (`dirty`) | Required | Omitted | Required |

Both new predicates still require `l.2.2 = Sum.inl x`. The strong
record extends the weak one with `dirty`. The release label must
mention a name in `x.wait ∪ x.env.free`, the payload must contain
a cell for a nonprivate free copy, or it must share a token with
`x.park`. The coercion `FwdAt.coeW` forgets this condition.
The weak relation retains the product, phase, support and fit clauses.
An entry in the own thread table puts its key in the domain, so
`thPriv` rules out the antecedent of the former `dirtyTh`.

## Bindings, marks and endpoints

The [binding and flush obligations][obligations] both assume
`FwdHyp`. Neither is proved at this pin. The original comments
name `PoolLazyFwdBind.lean` and `PoolLazyFwdFlush.lean`, which are
absent from this revision.

- `FwdBindOk` starts at a weak state with `lbl.given ⊆ Dl` and
  `Disjoint lbl.names x.wait`. It gives an unchanged or bound state
  and a new list. Every remaining pair belonged to the old list and
  its second component is outside `lbl.given`. There is no converse
  inclusion or exact filter equation. The shown token parts agree.
  The real state, renaming, ghost, lazy pool and known names stay
  fixed. This intermediate state need not be a point of the lazy run.
- `FwdFlushOk` gives zero or more unmarked lazy moves to a strong
  state with the same real state, renaming, predictions and ghost.
  Its type imposes no particular constructor on those moves.
- `FwdMoveToW` requires a first move with the given Boolean mark,
  then zero or more `false` moves to a weak endpoint. The new
  permutation agrees with `θ` on each `a ∈ D` such that `θ a ∈ l.1`.
  [`fwdMoveTo_of_W`][flush] appends the flush to that tail, preserving
  the first move and the agreement.

## What this import proves

Krishnaswami proves [entry][entry], [privacy][private] and [rest-pool
facts][rest]. He proves the conditional assembly of [three move
cases][moves], [nine thread cases][kinds] and [four join cases][join].
The copy case of join asks for a thread-table entry outside `priv`,
which `thPriv` excludes.

The move obligation retains the copy and payload guards and adds one
for a real `RsThr` labeled `.node (.stop a p)`. It requires
`θ a ∈ x.priv`. In the thread case the stop label itself triggers
the requirement. The source’s `S4KeepOk` must supply this guard.
The revised stop proof in `PoolLazyFwdThrStop.lean` takes no
`FtsGapOk` premise. It proves the guarded case. The source
removes the nonprivate stop cases and `PoolLazyFwdThrStopB.lean`.
This leaves the earlier unguarded question unchanged.

The step, continuation, stop and other individual case proofs in
separate upstream files are outside this import. The [whole-stage
statement][run] retains its full hypotheses. No general forward
simulation, `S4KeepOk` or full `Unif` follows from this core.

The [transition proofs and comparison with `3d458426`](krishnaswami-split-transitions.md)
are available in a separate import at the same pin.

## Independent checks

Silmaril’s [generic clients][clients] rule out nonprivate thread-table
entries and compare weak and strong move targets. Only the direction
from weak to strong uses the flush and forward hypotheses.

The [standard clients][cases] show entry and a real and lazy pool
return. A separate pair of occupied states satisfies the new strong
relation with `[(1,3)]`. With the same states and
`[(1,2),(1,3)]`, the **released `e2a996fe` relation** holds and the
new weak one fails. This test makes no reachability claim for the
occupied states. The earlier release has a heap clause of its own.
The test does not identify it with `3d458426`.

## Attribution and reproduction

Krishnaswami supplied the definitions and proofs in
`lean/SSA/SC/Thread/`. His commit credits Claude Fable 5.2 and
Claude Opus 5.5 as co-authors. Silmaril adapted the imports, field
notation, comments and proof layout, and added the clients and checks.
The [map][map] covers 38 source commands. The [checker][check]
compares 75 declarations with source locations and eight additional
generated records, including constructor reductions and definition
values, and 40 uses of named SSA theorems including projections.
Structure eliminators are compared through kernel-checked recursor
applications. The checks include both import orders, hidden proof
owners, transitive axioms and fresh kernel replay.

With local dependencies installed, run from the repository root.

```sh
bash tests/ssa/split-s3/check.sh
```

To also regenerate the 20 split modules and check the original
compiler export, supply a local Git store with both revisions and
a built Lean 4.34.0 project at `f590ad4c`.

```sh
bash tests/ssa/split-s3/check.sh "$SSA_GIT" --lean-dir "$LEAN_F590AD4C"
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[shown]: krishnaswami-free-shown.md
[root]: ../../../Silmaril/SSA/KrishnaswamiSplitS3/Thms.lean
[defs]: ../../../Silmaril/SSA/KrishnaswamiSplitS3/Thread/PoolLazyFwd/Defs.lean
[entry]: ../../../Silmaril/SSA/KrishnaswamiSplitS3/Thread/PoolLazyFwdStart/Thms.lean
[private]: ../../../Silmaril/SSA/KrishnaswamiSplitS3/Thread/PoolLazyFwdPriv/Thms.lean
[rest]: ../../../Silmaril/SSA/KrishnaswamiSplitS3/Thread/PoolLazyFwdThrLem/Thms.lean
[obligations]: ../../../Silmaril/SSA/KrishnaswamiSplitS3/Thread/PoolLazyFwdW/Defs.lean
[flush]: ../../../Silmaril/SSA/KrishnaswamiSplitS3/Thread/PoolLazyFwdW/Thms.lean
[moves]: ../../../Silmaril/SSA/KrishnaswamiSplitS3/Thread/PoolLazyFwd/Thms.lean
[kinds]: ../../../Silmaril/SSA/KrishnaswamiSplitS3/Thread/PoolLazyFwdThr/Thms.lean
[join]: ../../../Silmaril/SSA/KrishnaswamiSplitS3/Thread/PoolLazyFwdThrJoinA/Thms.lean
[run]: ../../../Silmaril/SSA/KrishnaswamiSplitS3/Thread/PoolLazyS4/Defs.lean
[files]: ../../../tests/ssa/split-s3/inputs.tsv
[map]: ../../../tests/ssa/split-s3/f590ad4c.tsv
[check]: ../../../tests/ssa/split-s3/check_core.py
[clients]: ../../../tests/ssa/split-s3/Clients.lean
[cases]: ../../../tests/ssa/split-s3/Cases.lean
