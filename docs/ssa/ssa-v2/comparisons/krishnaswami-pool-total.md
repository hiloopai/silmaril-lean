# Neel Krishnaswami’s totality and read-only return proofs for SC pools

At any part that admits a fitting start, a totally safe, read-only SC
thread refines a single return. This proves the `RoEndsTot` premise
of [the corrected discard law][law] for **every thread model and
effect algebra**.

[**Neel Krishnaswami**][credit] stated the premise in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 and
`lean/SSA/SC/Conc/EqPoolRunsLaw.lean` at
`09a15d4ccecb905ab16935211bb858940ddeeda6`. He wrote all 16
declarations and proofs indexed here at
`3a3081d7765744e3923f6407a11dfff9a05bec73`. The law file is identical
at both revisions. Silmaril split headers from proofs, adapted shared
names and added the clients on 17 December 2026.

For the related question of replay from a prescribed solo return, see
[sequencing and iteration in §7.14](deterministic-done-bind.md).
For upper trees shared by multiple holdings, see
[total witnesses for loops and read-only invariants](uniform-total.md).

## Get the return bound

Import [`Silmaril.SSA.KrishnaswamiPoolRunsTot.Thms`][all].
Use [`SSA.Ref.roEndsTot`][reg] for a designated model or
[`SSA.SC.Std.roEndsTot_std`][std] for the standard heap. Both also
resolve under `SSA.Designated`. The region premise is semantic
`ValidOrder` in mode `.tot` with a read-only effect. At an environment
`γ`, a part `q ∈ P.sat γ` and a reservation `D` covering `γ` and
`q.1`, supply `HasStart` for any nominal result type. The conclusion
is `∃ e, LeRet I.Mt T.sem D (c.den γ) (Tree.ret e) q.1`.

The same `e` works for all fitting observers. By
[`LeRet.ret_unique`, `supp_ret` and `exists_end`][end], it is unique,
supported in `D` and attainable with the original part at a fitting
start whose observer makes no moves. With no start, the discard
assembly uses `LeR.of_not_hasStart` and needs no witness.

For the three region laws (discard, duplicate and commute), apply
`SSA.Ref.poolRoLawsOrder` to `SSA.Ref.roEndsTot` and
[`SSA.Ref.poolRoLawsTrees hE hI hW1 hL`][trees]. Equivariance,
no invention, W1 and locality enter through the tree laws. The
[standard client][g1client] supplies both inputs with no additional
hypotheses. Krishnaswami gives this application the name
`poolRoLawsOrder_std` in `lean/SSA/SC/Std/SoundRunsOrderLaws.lean`
at `8692d8922d19844b1b1c580133001f0ab39d079a`.

## Exclude autonomous divergence

After any finite run of a totally safe SC thread, the pool cannot
diverge on its own. This covers forks and arbitrary observer moves
during the prefix. It rules out both a thread at bottom and an
infinite sequence of internal steps. The rank argument allows
infinitely many observer moves and makes no claim of freedom from
joint deadlock.

The smaller [rank-only import][root] suffices here.
For a total safety proof `hs` at reservation `D` and `sub : D ⊆ D₁`,
use `SSA.Machine.SafeDTot.not_divAt hs sub T t o q q'`.
The table, thread id, token and observer states are arbitrary.
The theorem needs no fitting start, read-only effect, locality,
equivariance, W1 or nonblocking assumption.
For [hereditary totality](../krishnaswami-hereditary-div.md),
Krishnaswami proves the same exclusion with machine laws, a named
fitting start and a compatible stop post.

The shared predicate is `Machine.SafeDTotRev True`. The author’s
`Machine.SafeDTot.not_divAt` resolves to `Machine.SafeDTotRev.not_divAt`.
The `Rev` suffix identifies the revised total clauses, also used in
[the simultaneous soundness proof][sound]. It keeps the older safety
predicate available separately.

## Proof index

The [definitions][defs], [rank statements][rank], [rank proofs][impl]
and [return statements][return] cover `Thread/PoolTotDiv.lean`. Pool names are
available in both `SSA.Pool` and `SSA.SC.Pool`.

| Declaration | Role |
| --- | --- |
| `Step.safeDTF` | Classify a step as removal, replacement or fork. Precision and cancellation identify the successor parts. |
| `TotAt`, `GoodTot`, their `.mono` lemmas | Each live thread has a total safety proof at its own ordinal rank and a subset of the pool’s known names. Growing the latter preserves the ranks. |
| `GoodTot.step`, `.not_div` | Internal steps strictly decrease the multiset of ranks. At a fork both new ranks are smaller than the original. A safety clause excludes bottom. |
| `GoodTot.move`, `.reach`, `.one` | Observer moves preserve ranks. Initialize from one thread and propagate the invariant through any finite prefix. |
| `Machine.SafeDTot.not_div`, `.not_divAt` | Exclude autonomous divergence at entry and at every reachable observer state, respectively. |
| `LeRet.not_le_bot_of_tot`, `RoR.ends_of_tot` | At a fitting start, [`div_of_le_bot`][conv] would give autonomous divergence of the initial pool. Total safety rules it out, leaving the return alternative of `RoR`. |
| `Ref.roEndsTot`, `SC.Std.roEndsTot_std` | Choose an allowed level and lockset from the input token, apply the total triple, and extract `RoR` from the effect. Specialize to the standard heap. |

Nondivergence of the first **machine segment** alone allows bottom
after synchronization. The corrected discard field requires the
return bound. Total safety excludes divergence of the whole **pool**,
including execution beyond that first synchronization.

The [G1 client][g1client] constructs a fitting start for the zero
cell in [Krishnaswami’s fork/join example][g1]. At the wide post the
region is semantically total and read-only, so it refines `return ()`.
The threadwise join rule still tests other cell values. Strengthening
the post to preserve the zero cell fails total safety even for a
lockset-free invariant. Thus this proof discharges `RoEndsTot` while
`RoInvAtR .tot` remains false in general.

| Source under `lean/SSA/SC/` | SHA-256 |
| --- | --- |
| `Thread/PoolTotDiv.lean` | `40d1c7273b0bde3f80b2e2b14c7665136ae888610844d83ea5d7f05152a1db14` |
| `Conc/EqPoolRunsTot.lean` | `df99716ae9ddfbbc291084256f31c33c86d39a1ea964a68d879f9b0e12fdf0bb` |
| `Std/EqPoolRunsTot.lean` | `da3f0cc28ed2591c4ef6b14ed255b88566336527799805ca0bd72875f4d8d2d9` |

## Reproduce

Run both the [rank][client] and [return][g1client] clients.

```sh
m=Silmaril.SSA.KrishnaswamiPoolRunsTot.Thms
lake build --wfail "+$m" +Silmaril.SSA.RunEffectInvariant.Thms \
  +Silmaril.SSA.KrishnaswamiPoolRunsRo.Std.EqPoolRunsRo.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/PoolTotDiv.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/PoolTotReturn.lean
lake env leanchecker --fresh "$m"
make check CHECK_TARGETS="+$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[law]: krishnaswami-pool-runs-law.md
[trees]: krishnaswami-pool-runs-ro.md
[all]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsTot/Thms.lean
[reg]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsTot/Conc/EqPoolRunsTot/Thms.lean
[std]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsTot/Std/EqPoolRunsTot/Thms.lean
[return]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsTot/Thread/PoolTotDiv/Return/Thms.lean
[end]: ../../../../Silmaril/SSA/KrishnaswamiRunEffects/Thread/EffREnd/Thms.lean
[conv]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsRo/Thread/EffRConv/Thms.lean
[g1]: total-invariant-on-runs.md
[g1client]: ../../../../tests/ssa/krishnaswami/PoolTotReturn.lean
[root]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsTot/Thread/PoolTotDiv/Thms.lean
[defs]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsTot/Thread/PoolTotDiv/Defs.lean
[rank]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsTot/Thread/PoolTotDiv/Rank/Thms.lean
[impl]: ../../../../Silmaril/Proofs/SSA/KrishnaswamiPoolRunsTot/Thread/PoolTotDiv/Rank.lean
[sound]: krishnaswami-sound-runs.md
[client]: ../../../../tests/ssa/krishnaswami/PoolTotDiv.lean
