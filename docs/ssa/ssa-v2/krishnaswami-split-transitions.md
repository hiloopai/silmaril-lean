# Which moves can the lazy pool match after the S3 split?

[Neel Krishnaswami][notice] proves that the lazy pool can match a guarded
step of the real pool in one step. He also proves the continuation case
and five of the nine kinds of move by a thread running beside the loop
round. A stopping thread must have a private name after renaming.

This [optional import][root] completes the port of the Lean changes
from `3d458426bf8193e9c250397f91c85c21fafa2091` to
`f590ad4c25f3d06f230ba6003979ce238038d957` in *ssa-v2*. It includes
the [split relation and its core proofs][core] and uses the
[earlier thread proofs][previous] where the declarations are unchanged.
The scope below is as of 18 December 2026.

```lean
module
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thms

open SSA.Vf590ad4c.SC.Pool

#check fwdStepOk
#check fwdMoveContOk
#check fwdThrStopOk
#check fwdRunOk_of
#check FwdAt.iff_previous
#check FwdMoveTo.previous
```

For an individual theorem, import the corresponding header, for example
`Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrStop.Thms`.
The three comparison theorems also have a [separate header][bridge].

## A step and a move give different guarantees

The [step theorem][step] covers ten round-pool cases. Applying
[`FwdStepOk`][obligations] requires `FwdHyp`, strongly related states,
an actual real step, `CopyKept`, safe lazy actions and an empty real
result table after the step if the real rest was occupied. It gives one
lazy step with unchanged environment, rest state and prediction list,
and a strong endpoint. The ghost and permutation may change.

For a move, `FwdMoveTo` requires a first lazy move with the real
Boolean mark. Zero or more unmarked moves follow. The endpoint must
satisfy the strong relation. For steps and moves alike, the new
permutation agrees with the old one on each real known name whose old
image was already known to the lazy pool.

[Continuation][cont] covers collection of a result under the real move,
fit, freshness, payload, mark, pool and result conditions in
`FwdMoveContOk`. The [thread cases][kinds] cover a quiet action, fork,
lock creation, stop and detach without an additional case premise.
The [stop proof][stop] uses the new guard `θ a ∈ x.priv` for a
rest-thread stop at `a`. A join or detach at a nonprivate own-table
entry contradicts `thPriv`. The predecessor's `FtsGapOk` remains
a premise of its stop theorem.

## What remains conditional?

At fixed parameters the [Silmaril client][clients] composes
Krishnaswami's proofs of `FwdStepOk` and `FwdMoveOk`. These fifteen
additional premises suffice for the move part.

| Move case | Premises |
| --- | --- |
| Old threads | `FwdEnvOldMakeOk`, `FwdEnvOldAfterOk` |
| Underlying environment | `FeeAfterQuietOk`, `FeeAfterNodeOk` |
| Join | `FtjOutOk`, `FtjBindOk` |
| Acquire | `FtaCopyOk`, `FtaOutOk`, `FtaBindOk` |
| Release | `FtrCopyDirtyOk`, `FtrOutOk`, `FtrFlushOk`, `FtrPrivTkOk` |
| Destroy | `FtyOutOk`, `FtyBindOk` |

The comments in `PoolLazyFwdEnvOld.lean` and `PoolLazyFwdEnvERest.lean`
describe obstructions to two of these cases. Even the weak relation
excludes the two proposed overlaps. By `keyFree`, a lazy round thread
id cannot be a free stand-in of the liberal environment. By `privTk`,
that environment's part has no token at a private name of the rest.
The client `excludesTwoOverlaps` checks these consequences. It leaves
both move obligations open.

General binding and flushing remain obligations. `FtrFlushOk` concerns
a release case, while `FwdFlushOk` takes any weak state to a strong
one. The [stage invariant][invariant] requires thread-table privacy
for the stage and each opaque round reading. [`fwdRunOk_of`][run]
assumes `S4KeepOk`, including preservation and the guard on stops.
The run obligation quantifies step and move assumptions over
environments and also retains the uniformity, refinement and result
hypotheses. This import proves neither general S3 moves, S4
preservation nor full `Unif`.

## Comparing particular states

Silmaril proves that at the same parameters and states, strong
`FwdAt` is equivalent to the [previous relation][previous] together with
`(pre.map Prod.fst).Nodup` and `x.pool.th.dom ⊆ x.priv`.
The first field concerns stand-ins. Distinct predictions were already
required by `Proph.nodup`. The second field makes the premise of the
former stopped-copy condition `dirtyTh` impossible. The free-lock
condition `dirty` is still required. `FwdMoveTo.previous` preserves
the first mark, the tail and all endpoint witnesses.

The [standard-heap client][examples] gets a lazy step by applying
`fwdStepOk` to a real return. It then applies `fwdMoveContOk` to a
real unmarked collection that leaves the rest occupied. Both relations
hold at the same endpoints. A separate example admits
`[(1,2),(1,3)]` under the previous relation but fails even `FwdAtW`.
There is no reachability claim for this duplicate-list example. The
tests also reject direct substitution of the new state and stop proofs
for their earlier counterparts.

## Attribution and reproduction

Krishnaswami wrote the definitions and proofs under
`lean/SSA/SC/Thread/` and credits Claude Fable 5.2 and Claude Opus 5.5
as co-authors. Silmaril adapted imports, field notation, comments,
simplifications and proof layout. The comparison theorems, clients and
checks are independent Silmaril work.

The [input inventory][inputs] covers the SC import list and every
forward and S4 file at either pin. The [command inventory][commands]
includes shared and retired names and file-private helpers. In the
later edition 202 public commands keep earlier owners. The [new
map][map] adds 112 commands in 46 files to the 38 already in the
core. The combined [compiler inventory][owners] covers 239 names with
source locations and 20 generated records. It includes constructor
reductions, projections and definition values.

From the repository root with dependencies installed, run

```sh
bash tests/ssa/split-transitions/check.sh
```

The [checker][checker] compares both import orders to pinned
fingerprints, including 2,347 named SSA theorem references across 95 proofs.
It checks public and hidden owners, the transitive axiom set and
fresh kernel replay. It elaborates the earlier clients, this guide and
both forms of the [numeral tactic][macro].

### How does the checker compare unions?

Lean 4.34.0 uses `Union.union` with `Finset.instUnion`. The pinned
nightly uses `Max.max` with `Finset.instMax`. The [matcher][pair]
accepts only a complete application to `Finset α`, the matching
instance and two operands. It checks the common universe, the element
binder and the adjacent decision binder. The native kernel checks
each enclosing expression that contains a union. The [constructor
test][constructors] proves by `rfl` that the explicit operation
equals the full `Finset.mk` term, including its proof of no duplicates.
The default check runs this test on the nightly. Source mode also runs
it on Lean 4.34.0.

There are 116 unions in 21 core records and 208 in 38 transition
records. Each compiler emits its native spelling and a second stream
using the other spelling. Both use the ordinary SSA name map and the
core's checked eliminator representation. The [comparison][comparison]
pins both native SHA-256 digests. In source mode it also compares the
streams byte for byte in both directions and in both import orders.
Controls reject partial and overapplied operators, mismatched types
or instances, ill-typed operands, and changes to either stream or
its counts.

The larger historical comparison includes `Set` unions and
intersections and `Finset` intersections. The [drivers][drivers]
remove all six operator and instance aliases from the temporary
maps. Each compiler checks its own applications in their enclosing
types, definition values and recursor rules. Only complete set
operations change spelling. Maxima on `Nat` and `SSA.RA.View` must
also have both operands and the corresponding instance. They keep
their original spelling. The historical comparison retains its rules
for definitional equality and pins the digests of the original exports
and public result tables.

### How can I run both compilers?

To regenerate the source split, recompute impact and repeat the
[cumulative comparison][cumulative] with Lean 4.34.0, supply local
Git objects and built projects. Both orders cover 22,632 earlier and
22,629 later declaration occurrences in 1,046 modules. Named proof
references are sets per proof. The comparisons allow the two compilers
to elaborate different proof terms.

```sh
bash tests/ssa/split-transitions/check.sh "$SSA_GIT" \
  --lean-dir "$LEAN_F590AD4C" --previous-lean-dir "$LEAN_3D458426"
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[previous]: krishnaswami-forward-threads.md
[core]: krishnaswami-split-s3.md
[root]: ../../../Silmaril/SSA/KrishnaswamiSplitTransitions/Thms.lean
[bridge]: ../../../Silmaril/SSA/KrishnaswamiSplitTransitions/Comparison/Thms.lean
[obligations]: ../../../Silmaril/SSA/KrishnaswamiSplitS3/Thread/PoolLazyFwd/Defs.lean
[step]: ../../../Silmaril/SSA/KrishnaswamiSplitTransitions/Thread/PoolLazyFwdStep/Thms.lean
[cont]: ../../../Silmaril/SSA/KrishnaswamiSplitTransitions/Thread/PoolLazyFwdCont/Thms.lean
[kinds]: ../../../Silmaril/SSA/KrishnaswamiSplitS3/Thread/PoolLazyFwdThr/Defs.lean
[stop]: ../../../Silmaril/SSA/KrishnaswamiSplitTransitions/Thread/PoolLazyFwdThrStop/Thms.lean
[invariant]: ../../../Silmaril/SSA/KrishnaswamiSplitTransitions/Thread/PoolLazyS4Inv/Defs.lean
[run]: ../../../Silmaril/SSA/KrishnaswamiSplitTransitions/Thread/PoolLazyS4Inv/Thms.lean
[clients]: ../../../tests/ssa/split-transitions/Clients.lean
[examples]: ../../../tests/ssa/split-transitions/Return.lean
[macro]: ../../../tests/ssa/split-transitions/Macro.lean
[inputs]: ../../../tests/ssa/split-transitions/inputs.tsv
[commands]: ../../../tests/ssa/split-transitions/commands.tsv
[map]: ../../../tests/ssa/split-transitions/f590ad4c.tsv
[owners]: ../../../tests/ssa/split-transitions/owners.tsv
[checker]: ../../../tests/ssa/split-transitions/check_transitions.py
[cumulative]: ../../../tests/ssa/cumulative/README.md
[pair]: ../../../tests/ssa/split-transitions/Pair.lean
[constructors]: ../../../tests/ssa/split-transitions/Constructors.lean
[comparison]: ../../../tests/ssa/split-transitions/compare.py
[drivers]: ../../../tests/ssa/split-transitions/operators.py
