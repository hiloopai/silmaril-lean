# O1(c) · Do equal ceilings suffice for amalgamation?

**No, even at an unbounded ceiling.** [**Neel Krishnaswami**][notice]
posed (A∪) in *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c)
at `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`. His
[one-lock candidate](coherent-union.md) uses different ceilings.
The two-lock construction and proofs here are independent Silmaril
work from 17 December 2026. They use his standard SC heap, five
observations on runs and [obligation-indexed total triple][pt].

## One ceiling, two exact locksets

Import [`Silmaril.SSA.EqualCeiling.Thms`][api]. Names below are in
`SSA.Pool.EqualCeiling`. The [subject][subject] acquires ℓ, releases
it and returns unit. Both locks protect the empty part. Take ℓ at
level 1, a different lock k at level 0, and ceiling 3. The common
post permits exactly the two [input holdings][data].

| Input | Recorded levels | Uniform upper tree |
| --- | --- | --- |
| Whole unheld ℓ and whole held k | {0} | Return. The [whole-lock equation][law] cancels the cycle on runs. |
| Unheld half of ℓ | ∅ | The cycle. Level 1 is below 3 and there is no held level to check. |

[**`Example.counterexample ne lt s`**][example] proves that each
singleton has a [uniform witness][bounds], their union has pointwise
witnesses, and their union has **no** uniform witness. It works for
any seed of reserved names, distinct addresses and level n of ℓ below
the common ceiling m. Taking n = 0 covers every positive m.
`Example.no_common` excludes every tree even at one fixed reservation
with any return post.

`Example.entries` proves [`HeldInv`][held], equality of recorded and
actually held levels, and existence of a fitting start above *any*
reservation. These are alternative starts. At the whole, the observer
owns nothing. At the half, it holds the other half of ℓ and owns k
unheld. [`fits_whole`, `fits_share` and `one_held`][locks] certify the
physical arrangements. There is no need for two simultaneous waiters
or an observer holding two locks.

## Why no third tree works

1. A common tree must be totally safe on the larger part and at
   least partially safe on the half. The [level test][below] forbids
   acquiring or joining while level 0 is recorded. Could the tree
   first release k? It must be safe with no held cells on the half.
2. [`lower_of_safe_subpart`][lower] follows both safety proofs. Precision
   aligns fork and lock splits, and formula resources contain no held
   cells. The smaller part stays free of held cells, so a principal
   release is impossible. This gives a total proof at ceiling zero on
   the larger part, keeping both posts and all child ceilings intact.
   The input token and the run comparison still use the original model.
3. In [`held_obstruction`][obstruction] the half-share subject blocks
   immediately beside the stationary holder. Sequencing with bottom
   [tests for deadlock before the principal return][progress], even
   with children. The run order requires the upper tree to match.
   `swap_held` shows that any part compatible with this observer
   also fits the complementary frame with k held and ℓ unheld.
   The ceiling-zero progress theorem then excludes the required deadlock.

## When the same program works

[`uniform_cycle`][control] permits any family of framed unheld shares
protecting the empty part, with explicit tokens. The level of ℓ must
be below the ceiling **and every recorded level** at each input.
If the post accepts each holding unchanged, the cycle bounds itself
uniformly. The [client][client] raises k to level 2, updates its token
and the post, and checks that the union now has a uniform bound.

The negative result allows different locksets at a common ceiling.
A [protected read with identical tokens](same-token-union.md) refutes
amalgamation at ceiling zero and realizes a one-round loop on a
different pair of inputs. Fitting starts here do not assert
reachability from an empty heap. The total triple is
required of the upper trees. The subject on the whole is compared
on runs, with no claim of a direct total typing derivation.

[X5(c) at one input](acquire-choice.md) uses a custom two-case
lock invariant to refute pointwise acquisition and sequencing.
The standard formula language excludes those two payloads.

## Reproduce

```sh
p=Silmaril.SSA.EqualCeiling.Thms
lake build --wfail "+$p" +Silmaril.SSA.CoherentUnion.Example.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/equal-ceiling-union/Client.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 EqualCeiling
lake env leanchecker --fresh "$p"
make check CHECK_TARGETS="+$p"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/EqualCeiling/Thms.lean
[example]: ../../../../Silmaril/SSA/EqualCeiling/Example/Thms.lean
[data]: ../../../../Silmaril/SSA/EqualCeiling/Example/Defs.lean
[subject]: ../../../../Silmaril/SSA/CoherentUnion/Example/Defs.lean
[locks]: ../../../../Silmaril/SSA/EqualCeiling/Locks/Thms.lean
[lower]: ../../../../Silmaril/SSA/EqualCeiling/Lower/Thms.lean
[obstruction]: ../../../../Silmaril/SSA/EqualCeiling/Obstruction/Thms.lean
[control]: ../../../../Silmaril/SSA/EqualCeiling/Control/Thms.lean
[progress]: ../../../../Silmaril/SSA/CoherentUnion/Progress/Thms.lean
[bounds]: ../../../../Silmaril/SSA/UniformTotal/Defs.lean
[pt]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/ValidTot/Defs.lean
[held]: ../../../../Silmaril/SSA/Krishnaswami/Thread/Held/Defs.lean
[below]: ../../../../Silmaril/SSA/Krishnaswami/Thread/Safe/Defs.lean
[law]: ../../../../Silmaril/SSA/KrishnaswamiOpSpecs/Thread/PoolLawReleaseR/Thms.lean
[client]: ../../../../tests/ssa/equal-ceiling-union/Client.lean
