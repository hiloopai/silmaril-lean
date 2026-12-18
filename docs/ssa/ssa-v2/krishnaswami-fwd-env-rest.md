# Two forward steps and the remaining environment cases

[Neel Krishnaswami][notice] proves the base and fork cases of a step by a thread
of the rest at `f0941925` in *ssa-v2*. He also proves three cases of a move by
the environment or by an old thread. His aggregate environment theorems each
take two further hypotheses. The statements here use the historical
`SSA.V0ec8184a.SC.Pool.FwdAt`. Krishnaswami dated the objections
at aadc952f (20:18:33 UTC) and the Lean increment at f0941925
(20:19:20 UTC), both on 17 December 2026.
See [the successor relations](krishnaswami-forward-names.md#which-historical-premise-fails)
for the precise limits of the two refutations.

```lean
module
import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thms

open SSA.Vf0941925.SC.Pool

#check fwdThrBaseOk
#check fwdThrForkOk
#check fee_start
#check fee_after_keep
#check feo_start
#check fwdEnvERestOk
#check fwdEnvOldOk
```

## What the move must accomplish

`FwdMoveTo` requires a lazy move with the real mark followed by zero or more
unmarked moves. The final renaming must agree with the previous one on the
real known names whose images were known on the lazy side. The endpoint
must satisfy `FwdAt` for the real successor. Each case retains its model,
related-state, real-transition, fit and freshness premises.

| Real transition | Krishnaswami’s result | Remaining hypotheses at this pin |
| --- | --- | --- |
| Step by a thread of the rest | `fwdThrBaseOk` for a quiet model action, `fwdThrForkOk` for a fork | The nine-way split still needs newlock, stop, join, detach, acquire, release and destroy. |
| Move by the underlying environment beside the old threads | `fee_start` before the result is taken. Afterward, `fee_after_keep` handles a quiet label with unchanged liberal product. | `fwdEnvERestOk` requires `FeeAfterQuietOk` for a changed product and `FeeAfterNodeOk` for a node. |
| Step by an old thread | `feo_start` before the result is taken with the free set unchanged | `fwdEnvOldOk` requires `FwdEnvOldMakeOk` when the free set changes in either phase and `FwdEnvOldAfterOk` when it stays unchanged after the result is taken. |

The [case client][cases] supplies the two proofs to `fwdMoveThrOk_of` and
checks the seven remaining premises explicitly. It also checks that missing
or swapped environment arguments fail. These results leave the full forward
simulation, `FwdRunOk`, S4 and `Unif` open here.

## Two manuscript objections

In `notes/concurrent/refinement.md` §4.15, lines 5937–5960, dated 17 December
2026 at `aadc952f4afabf8df887f73c403d666bc5bf6ea2`, Krishnaswami describes
two runs and says he has not checked them in Lean.

* For `FeeAfterNodeOk`, the liberal environment releases a lock private to
  the rest. The real table sees the lock. The lazy pool has no such entry.
  Krishnaswami proposes excluding liberal tokens at private keys.
* For `FwdEnvOldMakeOk`, an old thread forks at a free stand-in that already
  identifies a thread of the round. Krishnaswami proposes excluding free
  stand-ins from the pool keys and from tokens in the slots.

The author modules declare both obligations and use them conditionally.
They include neither refutation. The proposed exclusions are absent from
the historical statements. The notes also discuss proving existence of
products after a heap change, binding before a move and preserving table
invariants after writes. None of these repairs is asserted here.

## Independent comparisons

### Free stand-in at a round key

Import the [comparison header][comparison] separately. The fork proof formalizes
Krishnaswami’s fork example and adds a fresh-name control. The author
theorem header does not import it.

```lean
module
import Silmaril.SSA.KrishnaswamiFwdEnvRest.Comparison.Thms

open SSA.Vf0941925.SC.Pool.OldMake

#check hyp
#check related
#check realMove
#check freshTarget
#check noTarget
#check oldMake_false
```

The names are natural numbers. The heap is the unit algebra, the formula
denotes the empty part, and the observer makes no moves. No base action is
needed for the two real marked fork steps. The old parent has key 0, the round
has key 1 without a run token, the real rest is empty and the free set is
`{1}`. Both sides know `{0, 1}`. The comparison constructs `FwdHyp` and
the related state.

* With child 2, the free set stays unchanged and Krishnaswami’s `feo_start`
  supplies a lazy target.
* With child 1, the outer move makes no new name and learns `{1}`. Stripping
  the new private tokens keeps the shown part empty. At any proposed endpoint
  the environment and the round must both contain the image of 1 under the
  same permutation. The empty real rest forces the start phase, where
  `PreStart.libThr` forbids this overlap.

The [paired client][fork] checks both moves and the failure of the proposed
key exclusion at the start. The refutation concerns the quantified historical
implication. It gives no reachability result for this state and no conclusion
about a stronger invariant. The comparison does not formalize the lock example.

### Private handle in the liberal part

The independent [join proof][joinheader] tests Krishnaswami’s private-token
objection, using a stopped thread. It gives a different witness
from the release of a lock in his manuscript.

```lean
module
import Silmaril.SSA.KrishnaswamiFwdEnvRest.Comparison.Thms

open SSA.Vf0941925.SC.Pool.AfterNode

#check hyp
#check related
#check outer
#check realMove
#check noMarkedMove
#check afterNode_false
#check excluded
```

The heap, formulas and result reading are the same as in the fork comparison.
The observer now has one marked transition. It consumes the handle at 1 by
joining a stopped thread that left the empty part. Both the known and the
permanently fixed names are `{0, 1}`. The old pool and its free set are empty.
The rest has an inert thread at 0. On the lazy side, 1 is a private entry in
the rest’s table. On the real side, it is in the round’s table. The liberal
part contains the handle. The part shown to the lazy round removes it.

The [join client][join] checks the hypotheses and the related state, including
the after-result invariant. The marked join lifts through both environment
layers. The real table can delete the entry and the pool still fits.
`CopyKept` imposes no requirement at the private key.

There is no first marked move on the lazy side. The empty wait set rules out
a binding. Public moves are unmarked, and marking a thread step would require
the observer’s predicate at the source. The predicate holds only at the empty
part. The observer can supply its own mark on the join, but the lazy round’s
table has no entry at 1. The proof excludes all choices of the first move.

The private-token exclusion proposed in the notes fails here. This witness
refutes the historical `FeeAfterNodeOk` for one model. It establishes neither
reachability nor a counterexample under that exclusion. No sufficiency result
for the proposed repairs follows from either comparison.

## Source and verification

The [source digests][delta] cover all 14 Lean-tree changes from
`cf4d43945702a529c117269f94400e52b738a116` to
`f0941925ff744392f35ff862be1fee22e9cd6ad8`. The intermediate notes revision
has the same Lean tree as its parent. The notes at both later pins have
SHA-256 `45f28a8083f2b06d149ca1a47c14285a6602119ce63658fbd4df8b2ef4df2c77`.

The [declaration map][names] lists 33 theorems, four propositions and
`LzSt.ftbOut` from eleven new modules. `PoolLazyFwdThr` changes only
documentation. Its ten definitions and one theorem retain their earlier
owners. The remaining changes update the import list and layout counts.

The proof modules retain the author’s arguments. Namespace qualifications
replace field notation where the receiver has an earlier owner. The explicit
state type in `fwdThr_out_skel` preserves the original elaborated term.
Hidden proofs spell out automatically included variables where needed and
call the unused `hW` argument of `feo_bstep_least` by the name `_hW`.
The public signatures retain the original argument names.

See the [joint checks](krishnaswami-forward-names.md#checking-the-three-revisions)
for source comparisons, label reductions, proof replay and both import orders.

[joinheader]: ../../../Silmaril/SSA/KrishnaswamiFwdEnvRest/Comparison/Join/Thms.lean
[join]: ../../../tests/ssa/fwd-env-rest/Join.lean
[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[delta]: delta-fwd-env-rest.tsv
[names]: fwd-env-rest-names.tsv
[comparison]: ../../../Silmaril/SSA/KrishnaswamiFwdEnvRest/Comparison/Thms.lean
[cases]: ../../../tests/ssa/fwd-env-rest/Cases.lean
[fork]: ../../../tests/ssa/fwd-env-rest/Fork.lean
