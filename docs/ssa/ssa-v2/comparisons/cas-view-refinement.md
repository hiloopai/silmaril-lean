# When an ignored CAS can only restrict the continuation

[Neel Krishnaswami][notice] asks about one-way inclusion in *ssa-v2*,
`notes/concurrent/ra/cas.md` §5.4. **If the CAS can only mismatch,
every observed outcome with the prefix is possible without it.**
The direct continuation must be safe. The reverse inclusion can fail.
Success at equal expected and desired values changes the history and,
on gapped inputs, can add an observable reply.

## Which runs and which observations?

One main thread starts alone. It executes `cas(l, expected, desired)`,
ignores the reply and runs a finitely supported tree `r`. The comparison
starts `r` directly with the same memory and view. After the prefix,
`r` may fork, use locks, allocate, loop and mix ordinary and atomic
actions. Both pools use Krishnaswami's physical `RAV.Atomic.mach` and
`RPoolStep`. There is no SC translation, ghost protocol or fairness
assumption.

[The rule][api] is `SSA.CASViewRefinement.discard_refines`. It needs

1. A history at `l` whose first timestamp the caller has seen.
2. `MismatchOnly` at the caller's clock. No readable **matching**
   message has a vacant next timestamp.
3. No reachable fault when running `r` **directly**. Safety after
   acquiring a publication would leave the earlier start unchecked.

The desired value is unrestricted. On consecutive histories use
`MismatchOnly.chain_iff` with `h.lastVal ≠ expected`. Earlier matches
are harmless because their successors are occupied. On arbitrary
histories `mismatchOnly_iff` is equivalent to excluding successful
steps once the first timestamp is visible. The last message is always
readable, even if the clock is ahead of it.

[The comparison][defs] `Refines` establishes safety on both sides.
For every prefixed exit it gives a direct exit with the same binder
and result, a smaller or equal final main view, and memory below the
prefixed memory in `RAV.MLe`. This order fixes addresses, timestamps
and values while comparing each publication. `Refines.observed_le`
gives `Pool.OutLe` on the images of `outR` under `Over.eraseRun`.
These retain nominal results and the heap of last values. Outer
`none` marks possible fault and inner `none` possible divergence.
`Refines.deadlocks` compares possible deadlock separately.

## How the proof follows schedules

Under `Below`, control is identical and main, child, lock and
message views are ordered. Corresponding child and lock maps have
the same domains, including stored zero views. Thus any fresh name
chosen above is still fresh below.

| Public result | Role |
| --- | --- |
| `action_safe`, `action_step` | Reuse Krishnaswami's ordinary `msgOrder`. For atomic updates, the same timestamp is readable below, its successor has the same occupancy, and publication joins preserve the order. Unshare can reuse the new timestamp. |
| `Below.step`, `Below.reaches` | Replay the same scheduled instruction and private names. Fork and release copy ordered views. Join and acquire take ordered maxima. |
| `Below.refines` | Transfer reachable faults back to the safe start. Match exits by induction and divergence by a coinductive set closed under matched steps, including a thread at bottom. Physical actions never block, so stuck control transfers unchanged. |
| `discard_exits_iff`, `discard_refines` | Factor the singleton prefix. A mismatch binds no name, leaves memory unchanged and joins the message view. Apply the pool comparison to every possible next state. |

## Where the rule stops

- **Mismatch can remove a reply.** [Krishnaswami's two-message test](cas-discard.md)
  writes 0 then 1. The direct test can reply 0 or 1. The ignored
  `cas(l, 0, 0)` must acquire time 2. [`Examples.strict`][tests]
  proves strict erased inclusion and exhibits a scheduled return of 1.
- **Success always changes raw history.** `same_value_success` proves
  equality of the immediate erased heaps and incomparability under
  `MLe`. `success_raw` refutes inclusion of the raw `outR` sets with
  immediate return. `discard_ret_iff` makes the enabled mismatch
  condition necessary and sufficient for the stronger `Refines`
  test with immediate return.
- **An arbitrary gap can add a reply after erasure.**
  [`Examples.gap_separates`][tests] uses address 0 with value 0 at
  time 1 and value 1 at time 3. The prefix can successfully repeat 0
  at time 2. In both programs a mismatch at address 1 then acquires
  clock 2 for address 0. Only the prefixed program can now return 0
  from `cas(0, 5, 6)`. Both starts are fault-free.

The [gap construction][gap] is an independent test on arbitrary input
memory. It lies outside consecutive histories. The [initialized success rule](cas-timestamp-collapse.md)
proves inclusion after **erasure** for a singleton prefix and shows
why an existing peer can invalidate it. Assertion preservation for
ghost resources remains outside these physical comparisons.

## Run the public client

```sh
make check CHECK_TARGETS=+Silmaril.SSA.CASViewRefinement.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/cas-view-refinement/Client.lean
lake env leanchecker --fresh Silmaril.SSA.CASViewRefinement.Thms
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 CASViewRefinement
```

The [named clients][client] include a successful write constructing the
two-message test, an immediate return on success and the gapped witness.

```lean
import Silmaril.SSA.CASViewRefinement.Thms

open SSA SSA.Nom SSA.RAV SSA.CASViewRefinement

example (l : ℕ) (m : Mem ℕ)
    (e : m.val l = some ⟨CASDiscard.history l (.num 0) (.num 1)⟩) :
    let r := Examples.test l
    let V := RA.View.pt l 1
    Pool.OutLe (observed (start (discard l (.num 0) (.num 0) r) V) m)
      (observed (start r V) m) :=
  (Examples.strict e).1.observed_le
```

## Source and attribution

At [`bed92cca65c5cd18f093585f182c6932944f0ddc`][pin], lines 105–106
ask for larger-view simulation, 720–722 propose the inclusion in the
discussion of failure, and 966–968 give the test against equality.
The proposal persists at [`689b6d0ecb6b53ec173fd19382d91d3a749f3f63`][later],
line 820. The [first](../delta-cas.tsv) and [later](../delta-atomic-erasure.tsv)
inventories identify the two texts. The machine, scheduler, ordinary
message order and two-message example are Krishnaswami's. The choice
of the scheduled comparison, proofs and gap example are Silmaril
additions. The frozen definitions are unchanged.

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[pin]: ../krishnaswami-cas.md
[later]: ../krishnaswami-atomic-erasure.md
[api]: ../../../../Silmaril/SSA/CASViewRefinement/Thms.lean
[defs]: ../../../../Silmaril/SSA/CASViewRefinement/Defs.lean
[tests]: ../../../../Silmaril/SSA/CASViewRefinement/Examples/Thms.lean
[gap]: ../../../../Silmaril/Proofs/SSA/CASViewRefinement/Gap.lean
[client]: ../../../../tests/ssa/cas-view-refinement/Client.lean
