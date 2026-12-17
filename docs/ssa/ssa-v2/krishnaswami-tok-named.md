# Which names can change in an SC lock payload?

A free lock can store a heap pointer whose name is absent from its
invariant. Its **tokens** obey a tighter bound. Every name in them
occurs in the invariant. If a permutation fixes the invariant and the
owned heap addresses, it can change stored values while preserving both
the tokens and compatibility with an unchanged frame.

[Neel Krishnaswami][notice] proved these facts for the standard heap in
*ssa-v2* at `cd7d3314710bc0bb2a140bbb4a6c12b79718d731`.
The [manifest][files] covers the two new files and the import changes
in `lean/SSA/SC.lean` since `ccc6d3b1faa9648dbc227b94780c371d2d76cc27`.
Silmaril reused the existing table, heap, formula syntax and designated
thread model. It separated the longer proofs and wrote the [client][test].

## Public API

Import [`Silmaril.SSA.KrishnaswamiTokNamed.Thms`][all] for both
modules. The names in `SSA.SC.Pool` and `SSA.SC.Std` also work
in `SSA.Pool` and `SSA.Std`, respectively.

| Declaration | Exact scope |
| --- | --- |
| [`Pool.TokNamed sem`][defs] (F) | For every formula `φ` and satisfying part `p`, `supp p.2 ⊆ supp φ`. No bound on the world `p.1`. |
| [`Pool.TokNamed.free`, `.stopped`][pool] | Under (F) and `T.Good sem`, a free lock's invariant or a stopped thread's postcondition bounds its payload's token support. |
| [`Std.Body.toks_smul`, `Std.tokNamed`][std] | A permutation fixing the body fixes the tokens of every satisfying part. This gives (F) for `(SSA.Designated.SC.Std.thr A).sem`. |
| [`Pool.ValSwap own`][defs] (V) | Given `Join h g z`, fixing `own g` pointwise gives some `z'` with `Join h (π • g) z'`. Neither `h` nor its names need to be fixed by `π`. |
| [`Std.heap_valSwap`][std] | (V) with `own = Heap.dom`. Disjoint domains suffice. The address type needs decidable equality but need not be infinite. |

For example, `Body.ptAny l` permits a pointer to a name other than
`l`. The proof of (F) handles this by inspecting only the tokens.
It also handles separating conjunction, fractional lock shares and
thread handles. In (V) a renamed pointer can change the joined heap.
The conclusion gives no equality of the old and new worlds.

## Relation to pool uniformity

The labels here come from `notes/concurrent/refinement.md` §4.15
at the revision above. The [sequencing and iteration rules][through]
called T4 and T5 in §7.14 of `notes/concurrent/invariant-safety.md`
address a different predicate.

Krishnaswami's revised argument uses (F) to track whether tokens for
new entries can cross between a round and its surroundings (X, T0).
It uses (V) when the recorded surroundings must substitute a name
in a heap value. Neither law tracks a sequence of transfers by itself.
The following independent results explain what more is needed.

| Obligation | Available result and limit |
| --- | --- |
| T1–T3, record and replay the rest of a run | [Scripts][scripts] cut a run and reassemble compatible readings with the original marks. A substituted script still needs a compatible reading. |
| T4, possible disclosure | [`standard_source` and `standard_access`][round] use coverage and an initially absent name on the target. A source disclosure needs an initial table payload or a prior outside deposit containing that name. This does not identify an earlier receipt by the source thread. |
| T4, restoring a payload | The [client][test] derives `SameLayout r (π • r)` when `π` fixes the lock formula's support and the heap domain. Equivariance gives satisfaction of the same formula. [`repair_iff`][repair] then reduces immediate repair exactly to ownership of a share by the acting side. |
| T5, infinitely many rounds | [`divAt_same_image`][image] handles autonomous divergence. Infinitely many observer marks on one run follow under [joined batches][image] or [recurrence][recurs]. Matching each finite prefix alone does not give that run. |

The [nested-lock example][round] shows why the share matters. A share
can itself be inside a free lock. `repair_path` can use a route
through such locks when the editor has the starting share and the
required names. The new laws supply neither a route nor a compatible
choice of repairs throughout an infinite execution.

**Full uniformity still requires `hU`.** This release proves (F) and
(V) on the standard heap. It does not derive unrestricted `Unif`
from them or close T5. The [standard soundness theorem][sound] requires
`hU` for every flag enabling `.fixUnif` and separately retains
`hRoT` for `.roInv`. There is a [name-preserving rule][keeps] and a
[counterexample on a different history model][history].

The [later SC release at `efc4d371`](krishnaswami-pool-sides.md)
proves the symmetric token invariant (T0) under a return condition
and equality of token keys for each standard formula (F⁺).
The [SC pool release at `773b1808`](krishnaswami-pool-env-heap.md)
lifts (V) to pool fit and replay of one thread step under locality,
safety and freshness.

## Reproduce

```sh
k=Silmaril.SSA.KrishnaswamiTokNamed.Thms
d=tests/ssa/krishnaswami
make check CHECK_TARGETS="+$k +Silmaril.SSA.RoundNames.Repair.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true "$d/TokNamed.lean"
lake env lean -DwarningAsError=true --run "$d/ClosureAudit.lean" 2 KrishnaswamiTokNamed
lake env leanchecker --fresh "$k"
node "$d/check_docs.cjs"
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md#token-support-and-heap-renaming
[files]: delta-tok-named.tsv
[all]: ../../../Silmaril/SSA/KrishnaswamiTokNamed/Thms.lean
[defs]: ../../../Silmaril/SSA/KrishnaswamiTokNamed/Thread/PoolTokNamed/Defs.lean
[pool]: ../../../Silmaril/SSA/KrishnaswamiTokNamed/Thread/PoolTokNamed/Thms.lean
[std]: ../../../Silmaril/SSA/KrishnaswamiTokNamed/Std/TokNamed/Thms.lean
[test]: ../../../tests/ssa/krishnaswami/TokNamed.lean
[through]: comparisons/deterministic-done-bind.md
[scripts]: comparisons/pool-scripts.md
[round]: ../guides/ssa-round-names.md
[repair]: ../../../Silmaril/SSA/RoundNames/Repair/Thms.lean
[image]: comparisons/same-image.md
[recurs]: comparisons/recurrence.md
[sound]: ../../../Silmaril/SSA/KrishnaswamiDetThruAll/Std/DetConv/Thms.lean
[keeps]: comparisons/krishnaswami-fix-unif-runs.md
[history]: comparisons/history-uniformity.md
