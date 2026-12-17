# Recovering the SC heap comparison from the real rest product

Neel Krishnaswami proves the heap comparison used by the relational
forward simulation (S3) in SSA-v2 §4.15. This matters when the
environment changes the heap. After a move one can use the new
products and the lazy invariant to establish heap compatibility
**before** proving fit of the lazy successor.

```lean
import Silmaril.SSA.KrishnaswamiForwardHeap.Thms

#check SSA.V0ec8184a.SC.Pool.FwdAt.prodR
#check SSA.V0ec8184a.SC.Pool.FwdAt.node_notFree
#check SSA.V30ccd958.SC.Pool.fwdHeapInv
#check SSA.V30ccd958.SC.Pool.FwdAt.heapRel
```

## Which theorem to use

- At a related pair of states, apply [`FwdAt.heapRel H h`][related].
  Here `H` is `FwdHyp` and `h` is the [product edition of `FwdAt`][product].
  The real pool and the real rest product are renamed by `θ`. On the
  lazy side use the pool and the part shown by the rest.
- While constructing a successor, apply [`fwdHeapInv`][proof]
  directly. Its [contract][raw] needs the valuation swap law,
  equivariance of ownership and containment of ownership in support.
  Supply the prophecy, the pool and table comparisons at `bdPerm pre`,
  the empty real rest **table**, `BackInv` at the lazy state with
  liberal free names cleared, and the real product over the liberal
  part. This application needs neither `FwdAt` nor a successor fit.
- The [token lemmas][token] need the product relation alone. Tokens of
  the renamed real product belong to the lazy product and avoid the
  unmade liberal stand-ins. Given an actual node move and
  `lb.made = ∅`, the renamed entry name also avoids those stand-ins.

[`HeapRel`][rel] quantifies over **every finite set of slots with
equal parts**. Omit those slots from both products over locks, thread
entries and the environment. Given both products, any heap joining
with the real heap component can join with the lazy heap component.
The conclusion is directional. The resulting whole can differ.

Before collection, the two tables and the two environment parts
agree. After collection, [`FLx` and `FRx`][places] index the two
families of parts, including a phantom for an own thread entry
outside both the private names and the lazy table. If the environment
slot is omitted, associativity suffices. Otherwise `ValSwap` undoes
the renaming of the lazy rest product. Ownership equivariance
lets the proof show that the inverse permutation fixes the names
owned by that renamed heap.

## Three different obligations

| Source revision | Model laws in `FwdHeapInv` | Status at that revision |
| --- | --- | --- |
| [`15c66f83`][step] | `ValSwap`, ownership within support and ownership monotone at joins | Proposition. `FwdAt` has a heap field. |
| [`0ec8184a`][first] | Those three, ownership equivariance, (W1) and ownership of a join contained in the union | Proposition. `prodR` replaces the heap field. The heap lemma takes the obligation as an argument. |
| [`30ccd958`][last] | `ValSwap`, ownership equivariance and ownership within support | Theorem. The heap lemma only needs `FwdHyp` and the product relation. |

The [independent typed clients][clients] show exactly what follows.

- `intermediate` discharges the six-law statement.
- `earliestOfEquivariant` supplies the first statement **with an
  additional equivariance premise**. The final proof alone does not
  settle the first statement as written.
- `productIff` identifies the product relation under `FwdHyp`
  with the earlier relation conjoined with the real product.
  `productStep` checks that the two step obligations have different types.
- `earlierRest` specializes the strengthened backward case.

In [`BackInvRestAt`][back] Krishnaswami removes exactly the fit of
the successor. Initial fit, supports, the move, freshness, both outbox
tests and both equations on the tokens shown remain. The five
stronger results are `backInv_thr_out`, `backInv_thr_own`,
`backInv_env_thr`, `backInv_env_E` and `backInv_pub`.
The new `backInvOk` has its earlier statement and uses the revised
proofs. The backward relation itself is unchanged.

The [standard SC client][return] follows thread 3 through a return
and collection. Its result is pending after the step. After collection
the real rest has thread 3, so the heap lemma applies in its
backward-invariant phase. The client exhibits the matching lazy move
and unmarked tail. A separate slot calculation checks both destinations
of the same own entry.

The start, ten round-step cases and continuation are proved again
for the product relation. At these pins **two liberal environment
cases and nine rest-thread cases remain open**. The imports do not
discharge `FwdRunOk` or full `Unif`. At `cf4d4394` Krishnaswami
gives a [stage invariant and a conditional run theorem](krishnaswami-stage-invariant.md).

## Provenance and checks

See the [Krishnaswami SSA notice][notice]. The proofs and designs
are Neel Krishnaswami's. His Lean commits credit Claude Fable 5.2
and Claude Opus 5.5. The Silmaril adaptations and comparison clients
are separate. The [digest table][delta] lists the changes to
`lean/SSA/SC/Thread/PoolLazy{Fwd,Back}*.lean`, the SC imports,
layout and `notes/concurrent/refinement.md`.

1. `1eaa5edfc4ace55f7076f6f0564048a37d27f58e` introduces “The
   eighteenth pass”, parts 1–3, in the notes.
   `0ec8184ae625698120b233cec0121f25175dee98` implements the
   product clause and token results.
2. `93f8ff1bd7b40d42a8aa91a18c10705537332d7c` records parts 4–6.
   `30ccd958f37d44b101d9d423e986ba6e81917c83` implements the
   reduced heap premises and removes the backward successor fit.

The first map records 72 new or retyped declarations and the second
adds 20. Both include earlier owners. `HeapRel` moves in the source
but retains its first public owner. The three deleted heap transport
lemmas remain available in the [step release][step]. The final
edition reuses the product edition's `FwdAt` and step proofs.

Run the [checks][checks] from the root.

```bash
bash tests/ssa/forward-heap/check.sh
```

For direct comparison, use a local Git store and a separate Lean 4.34.0
build at each Lean revision in chronological order.

```bash
for build in "$PRODUCT_BUILD" "$HEAP_BUILD"; do
  (cd "$build" && lake --no-cache build +SSA.SC.Thread.PoolLazyFwd{Step,Env,Thr,Start,Cont,Tok} \
    +SSA.SC.Thread.PoolLazyBackOk +SSA.SC.Thread.PoolLazyS4Chain)
done
python3 -B tests/ssa/forward-heap/check_source.py "$SSA_SOURCE" "$PRODUCT_BUILD" "$HEAP_BUILD"
```

The [comparison][checker] checks 281 and 283 build inputs, regenerates
the split modules and tables, and compares the original exports with
the public exports in both import orders. Without source arguments
it uses saved fingerprints. The [forward adapter][adapter] retains
inherited binders and updates conditional rewrites. The [backward
adapter][back-adapter] checks the author edits before applying them
to the earlier split scripts. It includes the private helpers needed by
the changed cases. There are no imports of another topic's proof modules.

The [audit][audit] checks types, data values, constructors, recursors
and helper names, including the proof references in the public headers.
For the two generated equality deciders it maps the numbered proof
helpers and expands `Not p` to `p → False` only in their types.
The check compares the deciders' complete values. Structure eliminators
are compared with kernel-checked recursor applications. Theorem proof
terms can differ across compilers. Fresh kernel replay and a transitive
axiom check cover the public bodies and clients. The [client replay][replay]
checks the safe constructor indices and excludes just their two
nightly-only native implementations from the roots. It rejects any
unsafe or partial dependency, including those two implementations.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[step]: krishnaswami-forward-step.md
[first]: forward-heap-0ec8184a-names.tsv
[last]: forward-heap-30ccd958-names.tsv
[delta]: delta-forward-heap.tsv
[related]: ../../../Silmaril/SSA/KrishnaswamiForwardHeap/Thread/PoolLazyFwdTok/Thms.lean
[product]: ../../../Silmaril/SSA/KrishnaswamiForwardHeap/Product/PoolLazyFwd/Defs.lean
[proof]: ../../../Silmaril/SSA/KrishnaswamiForwardHeap/Thread/PoolLazyFwdHeapInv/Thms.lean
[raw]: ../../../Silmaril/SSA/KrishnaswamiForwardHeap/Thread/PoolLazyFwd/Defs.lean
[rel]: ../../../Silmaril/SSA/KrishnaswamiForwardStep/Thread/PoolLazyFwdStepHeap/Defs.lean
[token]: ../../../Silmaril/SSA/KrishnaswamiForwardHeap/Product/PoolLazyFwdTok/Thms.lean
[places]: ../../../Silmaril/SSA/KrishnaswamiForwardHeap/Thread/PoolLazyFwdHeapInvA/Defs.lean
[back]: ../../../Silmaril/SSA/KrishnaswamiForwardHeap/Thread/PoolLazyBackCase/Defs.lean
[clients]: ../../../tests/ssa/forward-heap/Clients.lean
[return]: ../../../tests/ssa/forward-heap/Return.lean
[checks]: ../../../tests/ssa/forward-heap/check.sh
[checker]: ../../../tests/ssa/forward-heap/check_source.py
[adapter]: ../../../tests/ssa/forward-heap/product.py
[back-adapter]: ../../../tests/ssa/forward-heap/back.py
[audit]: ../../../tests/ssa/forward-heap/Audit.lean
[replay]: ../../../tests/ssa/forward-heap/Replay.lean
