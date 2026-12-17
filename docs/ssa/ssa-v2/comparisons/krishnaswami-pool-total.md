# Neel Krishnaswami’s totality proof for SC pools

After any finite run of a totally safe SC thread, the pool cannot
diverge on its own. This covers forks and arbitrary observer moves
during the prefix. It rules out both a thread at bottom and an
infinite sequence of internal steps. It allows infinitely many
observer moves and makes no claim of freedom from joint deadlock.

[**Neel Krishnaswami**][credit] wrote the definitions and proof in
*ssa-v2*, `lean/SSA/SC/Thread/PoolTotDiv.lean` at
`3a3081d7765744e3923f6407a11dfff9a05bec73`. Silmaril split the
headers from the proofs, adapted shared names and added the examples
on 17 December 2026. The SHA-256 of the source file is
`40d1c7273b0bde3f80b2e2b14c7665136ae888610844d83ea5d7f05152a1db14`.

## Apply the theorem

Import [`Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Thms`][root].
For a total safety proof `hs` at reservation `D` and `sub : D ⊆ D₁`,
use `SSA.Machine.SafeDTot.not_divAt hs sub T t o q q'`.
The table, thread id, token and observer states are arbitrary.
The theorem needs no fitting start, read-only effect, locality,
equivariance, W1 or nonblocking assumption.

The shared predicate is `Machine.SafeDTotRev True`. The author’s
`Machine.SafeDTot.not_divAt` resolves to `Machine.SafeDTotRev.not_divAt`.
The `Rev` suffix identifies the revised total clauses, also used in
[the simultaneous soundness proof][sound]. It keeps the older safety
predicate available separately.

## Proof index

The [definitions][defs], [statements][rank] and [proofs][impl] cover
the first 12 declarations of the file. Below, pool names are
available in both `SSA.Pool` and `SSA.SC.Pool`.

| Declaration | Role |
| --- | --- |
| `Step.safeDTF` | Classify a step as removal, replacement or fork. Precision and cancellation identify the successor parts. |
| `TotAt`, `GoodTot`, their `.mono` lemmas | Each live thread has a total safety proof at its own ordinal rank and a subset of the pool’s known names. Growing the latter preserves the ranks. |
| `GoodTot.step`, `.not_div` | Internal steps strictly decrease the multiset of ranks. At a fork both new ranks are smaller than the original. A safety clause excludes bottom. |
| `GoodTot.move`, `.reach`, `.one` | Observer moves preserve ranks. Initialize from one thread and propagate the invariant through any finite prefix. |
| `Machine.SafeDTot.not_div`, `.not_divAt` | Exclude autonomous divergence at entry and at every reachable observer state, respectively. |

Nondivergence of the first machine segment alone does not exclude
bottom after a synchronization. The two final read-only consequences
in the source file require a separate result on comparison with
bottom. They are outside the rank API.

## Reproduce

The [clients][client] use a reachable pool, a supported return and
the original SC spellings.

```sh
m=Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Thms
lake build --wfail "+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/PoolTotDiv.lean
lake env leanchecker --fresh "$m"
make check CHECK_TARGETS="+$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[root]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsTot/Thread/PoolTotDiv/Thms.lean
[defs]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsTot/Thread/PoolTotDiv/Defs.lean
[rank]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsTot/Thread/PoolTotDiv/Rank/Thms.lean
[impl]: ../../../../Silmaril/Proofs/SSA/KrishnaswamiPoolRunsTot/Thread/PoolTotDiv/Rank.lean
[sound]: krishnaswami-sound-runs.md
[client]: ../../../../tests/ssa/krishnaswami/PoolTotDiv.lean
