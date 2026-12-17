# O1(c) · Can total witnesses be combined on compatible holdings?

**No.** [**Neel Krishnaswami**][notice] proposed the lock example
in *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c), revision
`95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`. The question and
candidate are unchanged at `ccc6d3b1faa9648dbc227b94780c371d2d76cc27`.
The proof excluding *every* common upper tree is independent Silmaril
work from 17 December 2026.

## Two holdings, one program

Import [`Silmaril.SSA.CoherentUnion.Thms`][api]. In
[`SSA.Pool.CoherentUnion.Example`][ex], `counterexample ℓ s` refutes
amalgamation (A∪) for any lock address ℓ and reservation seed s.
The two singleton inputs each have a [uniform bound][bounds].
Their union has pointwise bounds and **no uniform bound**.
`no_common` excludes every tree even if the reservation is chosen first
and the exit assertion is arbitrary.

The [subject][data] takes ℓ, releases it and returns unit.
`subject_den` identifies it with the standard region `n1L` at any
value of the unused location variable. We use the full SC heap and
formula universe. The level-zero lock protects exactly the empty part.
The common exit assertion permits the two original holdings.

| Input at ℓ, empty lockset | Upper tree and proof |
| --- | --- |
| Whole unheld lock, ceiling 0 | `whole_bound` uses return. Krishnaswami's [partial safety lemma][safe] and [whole-lock equation][law] justify the comparison. |
| Unheld half, ceiling 1 | `share_bound` uses the subject itself. [`cycle_total`][lock] proves that taking and releasing restores the share and lockset. |

`entries` proves `HeldInv` at every admitted lockset and gives a
fitting start above any reservation. Each bound works whenever the
reservation contains ℓ. The [client][client] checks both tokens, the
precise inhabited invariant, the region and both bounds.

## Why a third tree cannot work

A side thread might be stuck **after** the principal thread returns.
The [progress proof][progress] isolates blocking before return.

1. `beforeReturn_mono` appends bottom to both trees using
   Krishnaswami's run-valid sequencing laws. A return becomes a live
   bottom, which excludes joint deadlock. The five-observation order
   still holds on the half share.
2. A [stationary observer][half] holds the other half. The subject is
   immediately stuck. The fifth observation requires a reachable
   deadlock for the upper tree beside this same observer.
3. `progress` follows the principal thread through that run. Alongside
   its actual part, keep a total proof with the **unheld** complementary
   half added. This adds no heap data. Anything compatible with the
   observer's held half is compatible with its unheld half. Precision
   aligns the splits at forks and lock operations. At a dead state the
   principal thread would have to wait. Base actions cannot block, and
   no join or acquisition level is strictly below zero.

[`acquire_obstruction`][lock] needs only the upper comparison on the
half and ceiling-zero totality on the whole, with no principal stop.
It allows arbitrary continuations, return posts and child levels.
It assumes W1, persistence, machine and formula equivariance, no
invention, nonblocking base actions (I0) and precision of the lock
formula. The standard example supplies these hypotheses. The
[step analysis][proof] adapts Krishnaswami's `Step.safeDTF`.

## Scope

The ceilings differ. Raising the whole-lock ceiling to 1 and admitting
its updated token on exit lets the subject work on both inputs, as
the client checks. The [two-lock construction](equal-ceiling-union.md)
refutes A∪ even at a common ceiling when the held locksets differ.
Neither example constructs a loop or a syntactic typing derivation.
See the [token-only loop counterexample](uniform-total.md) and the
[uniform loop theorem under coverage](total-variant-loop.md).

## Reproduce

```sh
p=Silmaril.SSA.CoherentUnion.Thms
lake build --wfail "+$p"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/coherent-union/Client.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 CoherentUnion
lake env leanchecker --fresh "$p"
make check CHECK_TARGETS="+$p"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/CoherentUnion/Thms.lean
[ex]: ../../../../Silmaril/SSA/CoherentUnion/Example/Thms.lean
[bounds]: ../../../../Silmaril/SSA/UniformTotal/Defs.lean
[data]: ../../../../Silmaril/SSA/CoherentUnion/Example/Defs.lean
[safe]: ../../../../Silmaril/SSA/KrishnaswamiPoolTotLevels/Thread/PoolTotLevels/Thms.lean
[law]: ../../../../Silmaril/SSA/KrishnaswamiOpSpecs/Thread/PoolLawReleaseR/Thms.lean
[lock]: ../../../../Silmaril/SSA/CoherentUnion/Lock/Thms.lean
[progress]: ../../../../Silmaril/SSA/CoherentUnion/Progress/Thms.lean
[half]: ../../../../Silmaril/SSA/KrishnaswamiBridge/Thread/PoolStuckLaw/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/CoherentUnion/Progress.lean
[client]: ../../../../tests/ssa/coherent-union/Client.lean
