# When can an SC thread replay a step beside a changed heap?

[**Neel Krishnaswami**][notice] proves six theorems in *ssa-v2* at
`773b180849813a2c6b48645439f8c85c8ed5727a`. For a fixed pool, equal
environment tokens and a defined new product preserve fit. Replaying a
thread step also requires locality, safety and freshness. It preserves
the thread, the names made and the entire successor configuration.
**The names learned may change.**

Import [`Silmaril.SSA.KrishnaswamiPoolEnvHeap.Thms`][all]. The
[statements][api] and [proofs][impl] are Krishnaswami's. Silmaril
separated the proofs, clarified the support bound in the documentation,
and added compatibility exports, [clients][client] and comparison tests.

## The six theorems

The names below are relative to `SSA.SC.Pool`. They also resolve in
`SSA.Pool`, where the [original types][types] live. In a part `g`,
`g.1` is the world and `g.2` the tokens. The product
`BigJoin (σ.part g) σ.slots z` includes all slots of the same
configuration `σ`, including its table and the environment slot.

| Declaration | Line in `SC/Thread/PoolEnvHeap.lean` | Hypotheses and result |
| --- | ---: | --- |
| `prod_tok_env` | 49 | Given both products and `g'.2 = g.2`, the whole tokens satisfy `z'.2 = z.2`. |
| `FitsAt.env_heap` | 57 | Given an old fit, equal environment tokens and the new product, the pool fits `g'` with whole `z'`. |
| `FitsAt.valSwap` | 68 | Under (W1) and (V), fixing `own g.1` pointwise gives a fit beside `(π • g.1, g.2)` and `supp z'.1 ⊆ supp z.1 ∪ supp (π • g.1)`. |
| `Fits.valSwap` | 89 | Same renaming for existential fit, with no whole specified. |
| `Step.env_heap` | 103 | With (W1), local actions, an old step, equal tokens, a new product and the checks below, there is a step beside `g'` with the same `t, B, σ'` and some `N'`. No old fit is required. |
| `Step.valSwap` | 152 | Adds (V), an old fit and the pointwise fixing condition. Freshness for both the old whole world and the renamed environment world suffices. Gives a **starting** fit and a replayed step. |

[W1][w1] says that the support of a joined world is the union of the
supports of its summands. [V][v] says that a renaming fixing the owned
names of one summand preserves compatibility with the other. Neither
requires renaming the pool or the tokens. Neither asserts equality of
the old and new heaps.

For a base action `⟨k, v⟩` at thread `t` with part `p`, the step
rules require `M.step ⟨k, v⟩ p.1 ≠ none` and `Disjoint B (supp v)`.
In `Step.env_heap`, `B` must also avoid `supp z'.1`.
[`LocalAct.move`][local] constructs the outcome joined to the new
frame, keeping the answer and thread's new world. `PersAct.move`
already requires that join. The base constructor computes learned names
from the old whole and the answer paired with the output whole. Fork
checks a run token in the whole. The nine remaining constructors can
reuse their premises unchanged.

## Standard heap clients

These are independent Silmaril results in [`SSA.PoolEnvHeapClient`][client].

- `same_tokens` gives equality of whole tokens and equivalence of fits
  when both products exist. `fits_iff` uses the inverse permutation
  for the converse on a heap whose allocated addresses are fixed.
- `no_allocation` replays a step making no names at a sound state,
  for any same-token replacement with a product.
- `standard_step` uses `Std.localActD16`, `Heap.w1` and
  `Std.heap_valSwap`. Given `Sound` and `Known`, freshness for the
  known names covers the argument and old whole. The permutation
  fixes the environment's heap domain and the made names must still
  avoid the renamed heap. For example, a stored pointer may be
  renamed to an address outside the old set of known names.

## What remains in the uniformity argument

In `notes/concurrent/refinement.md` §4.15 (lines 3998–4020 and
4146–4234), Krishnaswami adds the pool step and fit for (a) and step 4
to the [token][v], [side][sides] and [run-renaming][run] results.
The problem arises at the continuation move that passes a round's
result through a map that may forget names. The six theorems above
keep the starting table fixed. The author distinguishes three further
obligations for substituting temporary names in the script.

| Obligation | Why a single step does not settle it |
| --- | --- |
| R1 · Transfers | An environment move can join a payload to the environment part. Changing the substitution at disclosure can require a further quiet move that preserves tokens. |
| R2 · Table entries | A renamed deposit can change what a later acquire, join or destroy takes. Restoring a lock payload requires access to the lock. See the [repair criterion][repair]. |
| R3 · Other rounds | Absence of early disclosure depends on the other rounds' scripts up to the same place. |

The proposed S0–S4 extract a marked run and round assignments, cut
each round, and prove non-disclosure and script validity jointly by
induction on position. These six results supply neither that induction
nor the join and infinite limit needed for unrestricted `Unif`.
The note also explains why treating location, thread and lock names as
disjoint sorts would add a hypothesis. None of these theorems assumes
that separation. See the [coverage guide][current] for separate results.

## Source comparison and checks

The [inventory][files] gives both SHA-256 digests for changes from the
direct parent `65c6efbd780080efc293bff9c46334581a70db0b`. The only
Lean changes are the new module and one import in `lean/SSA/SC.lean`.
`lean/LAYOUT.md` updates counts. The concurrent overview (line 204)
and Lean guide (line 441) summarize the additions to refinement §4.15.

The [checker][check] reconstructs the unsplit declarations, using a
pinned digest of the text from `universe u` onward without theorem
docstrings. It checks the public section binders and statements
literally. It elaborates the original proof scripts with their field
calls in `SSA.Pool`, using only the existing [pool side][side],
[token][tok] and [action][acts] headers. The split implementation
spells out four field calls. Both proof elaborations put the original
`[Nominal 𝔸 X] {M : Machine 𝔸 S W}` directly on the two step theorems
to retain the instance under warning-fatal compilation. The public
header keeps those binders in their original section.

The [Lean comparison][audit] checks unique public owners, universes,
binder names and implicitness, types, six forwarding theorems and
all eight implementation bodies including two generated helpers.
It maps moved constants and ignores elaborator scopes in binder names
and metadata in signatures. It compares proof bodies up to Lean's
alpha equivalence and contracts eta expansions in the forwarders.

```sh
k=Silmaril.SSA.KrishnaswamiPoolEnvHeap.Thms
d=tests/ssa/krishnaswami
make check CHECK_TARGETS="+$k +Silmaril.SSA.KrishnaswamiTokNamed.Thms \
  +Silmaril.SSA.RoundNames.Repair.Thms +Silmaril.SSA.KrishnaswamiPoolSides.Thms \
  +Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms \
  +Silmaril.SSA.KrishnaswamiRuns.Thread.PoolInv.Thms +Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms"
for f in TokNamed PoolSides PoolEnvHeap; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$d/$f.lean"
done
lake env python3 "$d/check_pool_env_heap.py"
lake env lean -DwarningAsError=true --run "$d/ClosureAudit.lean" 1 KrishnaswamiPoolEnvHeap
lake env leanchecker --fresh "$k"
python3 "$d/check_current.py" --indices
node "$d/check_docs.cjs"
```

With the three revisions in a local Git store, run
`lake env python3 "$d/check_pool_env_heap.py" "$SSA_V2"` to re-elaborate
from the pinned module itself. This also checks all six changed paths,
the parent and the seven reused predicate texts. All 89 transitive SSA
imports have identical Git blobs at the pin, its parent and the
[token release][v] at `cd7d3314710bc0bb2a140bbb4a6c12b79718d731`.
This comparison covers the addition on the shared Silmaril
dependencies. It does not rebuild the author's whole project.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[all]: ../../../Silmaril/SSA/KrishnaswamiPoolEnvHeap/Thms.lean
[api]: ../../../Silmaril/SSA/KrishnaswamiPoolEnvHeap/Thread/PoolEnvHeap/Thms.lean
[impl]: ../../../Silmaril/Proofs/SSA/KrishnaswamiPoolEnvHeap/Thread/PoolEnvHeap.lean
[types]: ../../../Silmaril/SSA/Krishnaswami/Thread/PoolParts/Defs.lean
[w1]: ../../../Silmaril/SSA/Krishnaswami/Run/Defs/Defs.lean
[local]: ../../../Silmaril/SSA/Krishnaswami/Par/Acts/Defs.lean
[side]: ../../../Silmaril/SSA/Krishnaswami/Thread/PoolSide/Thms.lean
[tok]: ../../../Silmaril/SSA/KrishnaswamiTokNamed/Thread/PoolTokNamed/Thms.lean
[acts]: ../../../Silmaril/SSA/Krishnaswami/Par/Acts/Thms.lean
[v]: krishnaswami-tok-named.md
[sides]: krishnaswami-pool-sides.md
[run]: krishnaswami-rename-run.md
[repair]: ../guides/ssa-round-names.md
[current]: current.md#uniformity-and-loop-simulation
[files]: delta-pool-env-heap.tsv
[client]: ../../../tests/ssa/krishnaswami/PoolEnvHeap.lean
[check]: ../../../tests/ssa/krishnaswami/check_pool_env_heap.py
[audit]: ../../../tests/ssa/krishnaswami/PoolEnvHeapAudit.lean
