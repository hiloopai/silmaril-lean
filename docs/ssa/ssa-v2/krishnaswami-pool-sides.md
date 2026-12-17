# Token keys on two sides of an SC pool

[Neel Krishnaswami][notice] proves two results in *ssa-v2* at
`efc4d371f26243b144b542219110dfae3b6fc4c4`. In
`notes/concurrent/refinement.md` §4.15, third reading of `Unif`
(lines 3913–3936 and 3960–3985), he calls them **(F⁺)** and
**(T0)**. They answer different questions.

- **Which keys can a replacement payload hold?** In the standard
  model, any two parts satisfying the same formula have identical
  sets of token keys (F⁺).
- **Which keys can cross between threads?** Under the [return
  condition](#where-the-return-condition-matters), the invariant
  separating the two sides persists at every finitely reachable state
  (T0, the symmetric case of X). This uses [token support (F)][f]
  and the world support law (W1). It does not require (F⁺).

## Public API

Import [`Silmaril.SSA.KrishnaswamiPoolSides.Thms`][all] for the
standard model, or just the [thread header][pool] for the generic
results. The following names are relative to `SSA.SC`.

| Declaration | Guarantee |
| --- | --- |
| [`Pool.tk`][defs], [`Pool.tk_join`, `Pool.tk_subset_supp`][pool] | Keys are the union of handle, lock-cell and run-token domains. Join takes their union. Names inside a token formula can enlarge its support without adding keys. |
| [`Pool.TokSame`][defs], [`Std.tk_statePart`, `Std.Body.tk_eq`, `Std.tokSame`][std] | A heap alone contributes no key. Formula satisfaction determines the key set even for separating conjunction and wildcard heap values. The law asserts neither existence of a satisfying part nor equality of heaps or token contents. |
| [`Pool.TblSides`, `Pool.Sides`][defs] | Entries outside both new sets have formulas supported by the initial names. An entry outside either set stores no key from that set. A selected thread avoids the other side’s keys. Other threads, the environment and the outbox avoid the selected side’s keys. |
| [`Pool.TAct.sides`, `Pool.EAct.sides`][pool] | A table action adds `l.made` to the acting side. At stop and release, (F) prevents depositing a new key in an old entry. An environment stop requires the run token. |
| [`Pool.Sides.init`, `.step`, `.move`, `.reach`][pool] | Initialize with no new entries from `Known` and a subset of the known ids. Pool steps can grow the selected side and entry sets. Environment moves can grow only the opposite entry set. |

In `Sides E D₀ A NA NB s`, `A` selects thread ids, `NA` and
`NB` track entries made by the two sides, and `s.1` contains
the names currently known. The [proof][proof] adds forked ids to
the selected side when their parent belongs to it. The **statement**
of `.reach` gives existential supersets and freshness of added ids
relative to `s.1`. It does not identify the sets with a recorded
trace of creators. Both entry sets are disjoint from `D₀`, and
`A` is disjoint from `NB`. Pairwise disjointness of `NA` and
`NB` is absent from the structure. The fields impose no exclusion
on the pool’s rest or its separate run-token map.

## Where the return condition matters

The outbox belongs to the other side. `.step` requires that no
currently selected thread is poised to return. `.reach` requires
that **in every state reachable from `s`**, each thread at
`Tree.ret` has an id in `s.1` and outside the starting `A`.
This also rules out returns by newly forked threads on either side.
Checking only the outbox or the steps taken on one path is weaker.
(W1) says the support of joined worlds is the union of their
supports. The step and move relations already include fit checks.

The [named clients][client] are Silmaril applications of the author’s
proofs. `valid_suffix` starts at any reachable cut of a standard-heap
`ValidRuns` execution with a named start, an allowed stop token and
initial fit. [`Valid.ret_id` and `Valid.ret_out`][ret] show that
only the main thread can return and that its result must satisfy
the postcondition. Its id is known at the cut. Thus it suffices to
exclude the main from `A`, or to have an everywhere-empty result
postcondition. Validity alone permits the selected main to return.
`wildcard_handle` computes a singleton key set, and `replacement`
applies (F⁺) to a free lock in a good table.

**Scope of the author’s proofs.** Neither theorem at this pin
establishes the one-way result across a selected return (X-one),
the script obligations T1–T5, or unrestricted `Unif`. The
[soundness theorem][sound] still takes `hU` when `.fixUnif` is
enabled. Independent arguments about recorded paths or receipts
are separate from this release.

## Pin and proof comparison

The [manifest][manifest] records all three changed Lean files since
`945d621412185caf8742b5dff0f7ac512a6180b3`. The Git tree of
`lean/` is `662b297f931367bdcbcf13463ee7fd9a5637e4da`.
`lean/SSA/SC.lean` adds one import. The other 100 files in the
two topics’ combined `SSA` import closure are unchanged since the
[earlier token release][f].

All 45 explicit additions retain their source names. Two are in
`SSA.FMap`, 40 in `SSA.SC.Pool`, and three in `SSA.SC.Std`.
The port reuses the pool types in `SSA.Pool` and the standard
interpretation `SSA.Designated.SC.Std.thr`. Exports retain field
notation on the reused types. The old headers and the names of
the soundness theorems are unchanged.

## Reproduce

```sh
k=Silmaril.SSA.KrishnaswamiPoolSides.Thms
d=tests/ssa/krishnaswami
make check CHECK_TARGETS="+$k +Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true "$d/PoolSides.lean"
lake env lean -DwarningAsError=true --run "$d/ClosureAudit.lean" 2 KrishnaswamiPoolSides
lake env leanchecker --fresh "$k"
node "$d/check_docs.cjs"
```

With a local Git checkout containing the author’s pin, the optional
[source comparison][runner] checks the digests and elaborates the
unsplit additions against the same public dependencies. The
[comparison][audit] checks types, binders and available bodies of
91 constants including generated helpers, and 34 forwarding proofs.
It accounts for proof namespaces, generated private names, binder
scopes and reductions of pair and table projections. Kernel replay
and the transitive axiom audit above need no author checkout.

```sh
lake env python3 tests/ssa/krishnaswami/check_pool_sides.py "$SSA_V2_CHECKOUT"
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[f]: krishnaswami-tok-named.md
[all]: ../../../Silmaril/SSA/KrishnaswamiPoolSides/Thms.lean
[defs]: ../../../Silmaril/SSA/KrishnaswamiPoolSides/Thread/PoolSides/Defs.lean
[pool]: ../../../Silmaril/SSA/KrishnaswamiPoolSides/Thread/PoolSides/Thms.lean
[std]: ../../../Silmaril/SSA/KrishnaswamiPoolSides/Std/TokNamed/Thms.lean
[proof]: ../../../Silmaril/Proofs/SSA/KrishnaswamiPoolSides/Thread/PoolSides.lean
[client]: ../../../tests/ssa/krishnaswami/PoolSides.lean
[ret]: ../../../Silmaril/SSA/KrishnaswamiGuarded/Thread/PoolValidSeq/Thms.lean
[sound]: ../../../Silmaril/SSA/KrishnaswamiDetThruAll/Std/DetConv/Thms.lean
[manifest]: delta-pool-sides.tsv
[runner]: ../../../tests/ssa/krishnaswami/check_pool_sides.py
[audit]: ../../../tests/ssa/krishnaswami/PoolSidesAudit.lean
