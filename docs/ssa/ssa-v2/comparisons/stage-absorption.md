# Keeping the external pool fixed at a loop collection

In *ssa-v2*, `notes/concurrent/refinement.md` §4.15 (e), (h),
revision `b8884ccbb1015da71537e83bd9d5c1c0ff11c642`,
[**Neel Krishnaswami**][notice] proposes reading a surviving child of
a round by a **tree**. Its return can start another round. Replacing
that continuation by a returned value can change the child literally,
even on a branch never taken by a run.

[StageAbsorption][api] gives independent Silmaril proofs at the first
collection. The new liberal observer takes in all the surviving
children. The selected public continuation and this observer still
merge to **the same pool at the same external state**, even if the
liberal side reserves more names. The same observer also serves as
the backward target for the renamed lazy continuation.

## Apply the result

Use [`absorb`][absorb] with a reader `d : Z → Tree … Y`. Here `Z`
is the round result type and `Y` the final result type. Supply

* infinite names with decidable equality, nominal data and separation
  algebra, [`BackHyp`][back] with `id : Y → Y`, and a marking
  predicate `F` preserved by permutations fixing the permanent names
  `G`. The machine, ownership, observer and token laws of `BackHyp`
  still apply, including locality and `TokNamed`.
* a lazy `PreStart` at reservation `D` with empty rest and old observer
  `o`. A prior `BRel` must relate the resuming observer with reader `d`
  to a liberal pool `v`. A prior [`LibJoinF`][joinF] must relate
  that pool and `o` to an external state `s` through permutation `π`
  and merged pool `m`.
* a lazy `LzThr` continuation and a pool `Move` for the same
  `.cont t z p tk`, with fits before and after. The collection
  **empties the round outbox**. The made set `B` avoids `D`.
  Supply a binding list `bs` compatible with the resulting lazy state
  `x` by `PrAt bs x`.

Write `D₁ = D ∪ N ∪ supp whole.1` for the lazy reservation after
collection (`N = B`), `U` for the second coordinates of `bs`, and
`K = D₁ ∪ U`. The theorem constructs one observer `q` with `LibOk`
and `q.free = o.free ∪ (U \ D₁)`.

| Thread beside `q` | Guarantee |
| --- | --- |
| Lazy continuation renamed by `bdPerm bs` | [`BackAt`][defs] at the collection, with backward target known at `K`. |
| Public continuation `d z` | `LibJoinF` at **every** liberal reservation `V ⊇ K`. The external reservation inside `s`, the whole of `s`, `π` and `m` stay fixed. |

For loops, [`link`][loop] sets `d = Tree.go b` for the public body
`b`. It uses [StageLink][link] with `G` supporting the original
body `c`, the map `τ` and the invariant `J₀`. For **every** finite
avoidance set, the renamed thread is literally `Tree.go c w`, with
`Sum.map id τ w = z`. The extra names `j = supp w \ K` avoid that
set and `K`. At `K ∪ j` the original result satisfies the sum
postcondition, the original thread is known and the public thread
has the external join. The choice of `q` precedes the avoidance set.
No support law for all of `b` or refinement between the bodies is
assumed.

## Why the join survives

The two prior relations already imply [`StageLink.Apart`][apart]
and hence `PreOut`. [`round_ids` and `apart`][join] work even if
the resuming observer has a nonempty rest. `BRel` counts **returned**
round IDs as active in `v`. The disjoint merge excludes old active
IDs, the fit of `m` excludes old returned IDs, and `LibJoinX.privIds`
excludes private entries. This argument needs neither validity nor
`PreStart`. The stronger token laws of `LibJoinF` matter later.

1. [`matched_move`][collect] takes an actual lazy observer event.
   The resuming observer takes the same label and Boolean mark with
   empty made and newly known sets. Its system reservation becomes
   `D ∪ supp whole.1`. `BRel` keeps the liberal state unchanged.
2. [`split_collect`][collect] finds `d z` already at `t` in `v`.
   The other threads form a pool `ρ` related to the survivors by
   `PRel (Cont d) NoRes`. [`supports_split`][partition] bounds both
   pieces by the old support of `v`. [`start`][start] uses this to
   enter Krishnaswami's backward construction at type `Y`.
3. [`BackAt`][defs] uses the released `LzBackT` with empty ghost
   and identity reader on `ρ`. Thus each survivor `u` contributes
   `Tree.bind u d`. [`BackAt.unique`][reader] proves uniqueness
   for fixed inputs when `x.bound = []`, as at first collection.
4. [`merge`][partition] regroups the disjoint thread and token maps.
   [`regroup`][join] intersects the new reservation with a support
   clear of free names, then adjoins the old public support. The
   private IDs and the merged resources stay fixed. This preserves
   token separation and the token condition `LibJoinF.loose`.

## When does a value reader suffice?

Given a tree target and disjoint active IDs of the survivors and old
observer, [`BackAt.matches_iff`][reader] characterizes when a value
reader `fz : Z → Y` gives the same target. For **each** surviving tree
`u`, `Tree.bind u d = Tree.bind u (Tree.ret ∘ fz)`.

In the [standard heap client][heap], a collection takes ID 0 while
peer 1 still holds a tree returning feedback. The binding exchanges
2 and 3. No equivariant function `ℕ ⊕ Unit → ℕ` exists for these
name actions. The [collection client][example] proves more about this
target. Even without equivariance, a value reader gives a return
where the absorbed peer is `⊥`. The selected lazy tree returns 3,
the selected public tree is `⊥` and the external reservation stays
`{0, 1}`. The example supplies both system moves. It makes no
validity claim for the peer.

## What remains open

This proves the **state** part of absorption. In `start`, the
auxiliary lazy system on `ρ` has a constantly false continuation
relation. Entry into that system does not transport a marked infinite
suffix from the original round. Such a transfer would need to justify
changing the child trees along the run and recover the reachable-state
safety and outbox conditions. `link` takes a compatible binding list
as input. It does not choose one from a run or extend `LzBackT` to
`K ∪ j`. The full `LinkOk`, [gate progress][prefix] and unrestricted
loop uniformity remain outside these results.

## Reproduce

```lean
module
import Silmaril.SSA.StageAbsorption.Thms

#check SSA.Pool.StageAbsorption.matched_move
#check SSA.Pool.StageAbsorption.apart
#check SSA.Pool.StageAbsorption.BackAt.matches_iff
#check SSA.Pool.StageAbsorption.absorb
#check SSA.Pool.StageAbsorption.link
```

Run the build, named clients, [ownership and axiom audit][audit]
and fresh kernel replay from the repository root.

```sh
set -eu
k=Silmaril.SSA
make check CHECK_TARGETS="+$k.StageAbsorption.Thms +$k.StageLink.Thms +$k.StandardLazyBack.Heap.Thms +$k.KrishnaswamiLiberalSound.Thread.PoolLiberalSound.Thms"
out=.lake/build/lib/lean/tests/ssa/stage-absorption
mkdir -p "$out"
for c in Heap Collection Replay; do
  lake env lean -DwarningAsError=true -o "$out/$c.olean" "tests/ssa/stage-absorption/$c.lean"
done
lake env lean -DwarningAsError=true tests/ssa/stage-absorption/Audit.lean
lake env leanchecker --fresh 'tests.ssa.«stage-absorption».Replay'
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[link]: stage-link.md
[apart]: ../../../../Silmaril/SSA/StageLink/Apart/Defs.lean
[prefix]: stage-prefix.md
[api]: ../../../../Silmaril/SSA/StageAbsorption/Thms.lean
[defs]: ../../../../Silmaril/SSA/StageAbsorption/Defs.lean
[absorb]: ../../../../Silmaril/SSA/StageAbsorption/Absorb/Thms.lean
[loop]: ../../../../Silmaril/SSA/StageAbsorption/Loop/Thms.lean
[collect]: ../../../../Silmaril/SSA/StageAbsorption/Collection/Thms.lean
[partition]: ../../../../Silmaril/SSA/StageAbsorption/Partition/Thms.lean
[start]: ../../../../Silmaril/SSA/StageAbsorption/Start/Thms.lean
[reader]: ../../../../Silmaril/SSA/StageAbsorption/Reader/Thms.lean
[join]: ../../../../Silmaril/SSA/StageAbsorption/Join/Thms.lean
[back]: ../../../../Silmaril/SSA/KrishnaswamiLazyBackOk/Thread/PoolLazyBack/Defs.lean
[joinF]: ../../../../Silmaril/SSA/KrishnaswamiLiberalSound/Thread/PoolLiberalSoundB/Defs.lean
[heap]: ../../../../tests/ssa/stage-absorption/Heap.lean
[example]: ../../../../tests/ssa/stage-absorption/Collection.lean
[audit]: ../../../../tests/ssa/stage-absorption/Audit.lean
