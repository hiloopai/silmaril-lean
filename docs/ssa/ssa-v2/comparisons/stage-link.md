# Resuming a loop after a lazy observer collects a result

[**Neel Krishnaswami**][notice] proposes a stage argument for loop
uniformity in *ssa-v2*, `notes/concurrent/refinement.md` §4.15,
revision `b8884ccbb1015da71537e83bd9d5c1c0ff11c642`.
A round returns either an exit or a feedback state. The observer reads
the feedback through a map `τ` that can hide names. The next stage needs
an **original** state that gives the observed feedback and whose loop
is exactly the continuation already running.

[StageLink][api] gives independent Silmaril proofs of this return
argument, including entry into Krishnaswami's split simulation.
The full comparison of infinite runs remains open at this pin.

[StagePrefix](stage-prefix.md) independently proves the first-collection
alternative for an already gated lazy run. It also lifts a matched
split response if the real move passes a gate with no exception.
[StageBatch](stage-batch.md) obtains a gated batch of the original
loop. [StageReader](stage-reader.md) proves the backward marked stage
under the stated observer laws. Its loop theorem requires a public
lazy batch at each reachable boundary. Even identical bodies can
[lack such a batch](stage-reader.md#when-the-first-mark-needs-an-exit)
when the first external mark requires collecting the final result.
[StageDemand](stage-demand.md) gives the checked counterexample.

## What the feedback theorem gives

Use [`SSA.Pool.StageLink.feedback`][feedback] at a lazy collection of
`inr b`. Write `G` for the permanent names, `c` for the original body
and `c'` for the body on the public states. The theorem uses the
following hypotheses.

* Names are infinite with decidable equality. Parts use a nominal
  separation algebra. Formulas, results, action arguments and replies
  have their standard nominal instances. A subset `sd ⊆ G` supports
  `c` and `τ`. The set `G` supports `c'` and the invariant `J₀`.
* The [backward laws][back] include W1, persistent and local actions,
  equivariance, `NoInvent`, the value swap and ownership laws,
  `TokNamed`, `TokSame`, a named observer and an equivariant value reader
  `fz`. These go beyond the run uniformity hypotheses `UnifHypR`.
* Supply the pre-collection `PreStart`, ID separation [`Apart`][apart],
  the lazy continuation and the matching pool move. Both pools must fit.
  The made set `B` avoids the reservation `D` and the pre-move whole
  heap's support. The auxiliary marking is constantly false. The
  underlying observer can still mark moves.
* At the post-move reservation `D₁ = D ∪ B ∪ supp whole.1`, the lazy
  system has a run with infinitely many marked moves. **Every state
  reachable** from this state has an empty round outbox and satisfies
  `SafeActs` on the remaining round pool.

First choose a liberal observer state `q` and a reservation `K ⊇ D₁`.
**For every** finite avoidance set, choose an original state `a`
and extra names `j` disjoint from that set and `K`. Then `τ a = b`.
At `K ∪ j`, the state is supported and the part satisfies the
invariant with `a`. The following conclusions use the same `q`,
post-move table, thread ID, part and run token.

| Tree | Conclusion |
| --- | --- |
| `c† a` | The single thread beside the liberal observer has an infinite marked run. |
| `c' b` | The public round satisfies `PreStart` and `Apart`, with all reserved names seen. |
| `c a` and `c a >>= Tree.rmap τ` | `StageOk` holds for the original round. The two initial states satisfy the split `SSA.Vf590ad4c.SC.Pool.FwdAt` with identity permutation, empty binding list and empty ghost. |

Only the auxiliary `PreStart` for the mapped body uses `LibSt.noFree q`.
The actual simulation uses `q` on both sides. The mapped body may
name an unmade stand-in even when the public round does not.
There is **no body refinement premise** and no conclusion that
`c'† b` runs. The [heap client][boundaryClient] deliberately uses
different bodies, constructs the split initial states and takes a
return step of the public round.

## Proof index for the stage proposal

All names below are in `SSA.Pool.StageLink` unless qualified.

| Part of §4.15 | Checked implication |
| --- | --- |
| (b), (d) Good results | [`Jr.namesPost_iff`, `Jr.smul_iff`][results] eliminate the existential reservation for `J = Machine.namesPost J₀` and characterize the forward `jEq` law by support of `J₀` on `G`. [`UnifOn`][unif] assumes support on `sc`, sufficient when `sc ⊆ G`. Monotonicity alone fails. |
| (d) Resumption | [`Rs`][defs] specializes Krishnaswami's [`resLeast`][least]. `Rs.iff_witness` gives the fixing condition on the read result. [`Rs.le_iff`, `Rs.inl_iff`][results] prove leastness for the forward result clause and exactly `ret y` on every exit, for arbitrary indexed `J`. |
| (d) Renaming | For supported `J₀`, `c` and `τ`, [`Rs.iff_exact`, `Rs.inr_iff`, `Rs.smul`][results] absorb the permutation into the original state. [`fwdHyp`][forward] still needs `BackHyp`, tightness and marking equivariance. `named_lazyOf` needs `UnifHypR`, `sd ⊆ G`, invariant support, a named observer and marking equivariance. |
| (a), (h) Hidden names | [`Rs.fresh_iff`][fresh] gives the exact criterion below. [`cont_target`, `link_target`][target] prove literal target equality for any compatible binding list. These proofs need no value reader. |
| (c) ID separation | [`Apart.step`, `Apart.move`][apart] keep active **and returned** round IDs clear of old threads, old results and private entries, from a `PreStart`. The [negative control][boundaryClient] satisfies `PreStart` and `PreOut` but violates `Apart`. It makes no reachability claim. |
| Return and re-entry | [`collected`][boundary] proves the ID, token, free-name and fit clauses at the one-thread target. [`restart`][restart] constructs a new `PreStart` for any supported function of the public result. [`enter`][entry] uses confined public keys and slots to start the original and mapped rounds. The empty stop postcondition uses `stopOk_empty`. |
| (f) Batching | [`SSA.Tree.dagger_batch`, `go_rounds`][batch] give literal function equality for every positive batch size and every body. `Rs.rounds` transports the result relation. At zero, `go_rounds_zero_iff` requires `c† x = ⊥` for every `x`. Krishnaswami's `Tree.rounds_go` works at zero with the **original** continuation. |

### Why can the next round start?

The old observer takes in the round's remaining children. The collected
ID occurs in the outbox, so it cannot occur among those children. The
`Apart` premise keeps it clear of the old IDs and private entries.
An empty ghost preserves the private set. The collection leaves the
table unchanged. Thus the table slots and the returned part inherit the
old whole's token exclusions. The observer hides its private tokens.
Its product has a support clear of unmade stand-ins, by `LibOk` and
naming of the underlying observer.

Intersect the confined pre-collection support with `D`. The intersection
supports the post-move table, contains the names in the collection
label and misses newly reserved stand-ins. Adding `G` still misses
them and supports the public round. Changing the round tree does not
change any slot's part. This is why the public round can supply the
key and token exclusions for the mapped round in `enter`.

### Which names must be reserved?

Under the three support assumptions, let `K` contain `G` and the
part's support. An exact representative can avoid every finite set
outside `K` precisely when `Rs` holds and `K` supports both the read
result and the chosen continuation. Rename the hidden names while fixing
`K`. For the converse, choose disjoint sets of extra names and intersect
the two supports. The continuation type need not be nominal.

[`link_inf`][suffix] works for exits and feedback, requiring only
`PreOut` for ID separation. It chooses one compatible binding list
`bs` before the avoidance set. With `U` the second coordinates,
`K = D₁ ∪ U`. Collection gives `N = B`. The renamed rest pool with
the post-move table is literally one thread at `Tree.go c z`. The
extra names are exactly `j = supp z \ K`. The backward relation holds
at `K`. At `K ∪ j`, `inf_union` transports the **existence** of a marked
run. Later fresh choices may change. The proof does not extend
`LzBackT` to that larger reservation.

The [binding example][binding] exchanges 1 and 2 and returns 2, outside
`D₁`. The [suffix example][client] supplies an actual collection,
repeated marked quiet moves and both reachability premises with no
remaining round peers. The suffix proof chooses its own binding list.

## Status of the full argument at the pin

The note reports conditional Lean reductions. Its cited
`lean/SSA/SC/Thread/PoolStage*.lean` and `lean/SSA/SC/Std/UnifStage.lean`
are absent at this revision. The reported results below therefore have
no author bodies to replay here. The [released loop theorem][runs]
retains `KeepsNames` for full forward refinement. The finite forward
clauses and the reverse direction already work without it.

| Status | Scope |
| --- | --- |
| Reported proved conditionally | `LBdry.start`, coinduction in `infs_of_stage` and `divF_of_stage`, transfer through tightening and halting, then `LeRet.unif_runs_of_stage`, `EqSemRuns.pool_unif_of_stage` and `unif_std_of_stage`. The infinite-run stage reduction `stageInfOk_of` takes two halves and, in (g), locality and `TokNamed`. The last two exceed `UnifHypR`. |
| Entry stated, forward progress open | The note reports a statement for `LFirst.fwd_start`. `enter` proves concrete entry for the [split relation][split]. The [stage reduction][stage] still takes `S4KeepOk`. `FwdRunOk` also needs transition obligations quantified over observers, chain hypotheses and body refinement. Matching marks alone does not specify the collection kind. StagePrefix uses the two split endpoints and permutation agreement to show which feedback keys survive the block. |
| Superseded choices | In (a), support of the loop can hide a name used by a round. In (e), a value reader can fail to exist or yield the wrong literal child tree. The [examples][hidden] verify both obstructions and the sharp restriction at batch size zero. One round need not produce a mark. The tree identity does not prove gate progress or a positive choice of batch on a run. |
| Absorption at collection | [StageAbsorption](stage-absorption.md) implements the tree reader at the first collection. Given the prior `BRel` and `LibJoinF`, an empty post-collection outbox and the stated backward laws, it preserves the external join at every larger liberal reservation. |
| Backward marked stage | [StageValid](stage-valid.md) derives the reachable suffix guards in the unchanged lazy system. [StageReader](stage-reader.md) transports them through the tree reader, projects an earlier external mark on feedback and renews the boundary. Its loop theorem takes a gated public batch premise at each reachable boundary. |
| Still open here | A forward argument allowing either external infinite marks directly or a positive public lazy batch, the full `LinkOk` and the divergence stage. For divergence the note leaves the two halves unstated and flags the use of `LibFut`, progress when the initial observer already satisfies the marking, and sharing `LibJoinF` with the false marking. |

The independent backward result uses the false auxiliary marking and
a gate with no exception. Correspondence with the unavailable author
predicates `StageBackInfOk`, `StageFwdInfOk` and `StageDivOk` is
unverified. Failure of Silmaril's batch premise leaves the guarded
split comparison, unrestricted `Unif` and removal of `hU` undecided.

## Reproduce

```lean
module
import Silmaril.SSA.StageLink.Thms

#check SSA.Pool.StageLink.feedback
#check SSA.Pool.StageLink.enter
#check SSA.Pool.StageLink.Apart.move
#check SSA.Pool.StageLink.Rs.fresh_iff
#check SSA.Tree.go_rounds
```

From the repository root run the scoped build, clients, [ownership and
axiom audit][audit], and fresh kernel replay.

```sh
set -eu
k=Silmaril.SSA.Krishnaswami
make check CHECK_TARGETS="+Silmaril.SSA.StageLink.Thms +Silmaril.SSA.StandardLazyBack.Heap.Thms +$k.Model.HeapMachine.Defs +$k.Thread.Cut.Thms"
out=.lake/build/lib/lean/tests/ssa/stage-link
mkdir -p "$out"
for c in Hidden Binding Suffix Boundary Replay; do
  lake env lean -DwarningAsError=true -o "$out/$c.olean" "tests/ssa/stage-link/$c.lean"
done
lake env lean -DwarningAsError=true tests/ssa/stage-link/Audit.lean
lake env leanchecker --fresh 'tests.ssa.«stage-link».Replay'
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/StageLink/Thms.lean
[defs]: ../../../../Silmaril/SSA/StageLink/Defs.lean
[apart]: ../../../../Silmaril/SSA/StageLink/Apart/Thms.lean
[batch]: ../../../../Silmaril/SSA/StageLink/Batches/Thms.lean
[boundary]: ../../../../Silmaril/SSA/StageLink/Boundary/Thms.lean
[entry]: ../../../../Silmaril/SSA/StageLink/Entry/Thms.lean
[feedback]: ../../../../Silmaril/SSA/StageLink/Feedback/Thms.lean
[results]: ../../../../Silmaril/SSA/StageLink/Results/Thms.lean
[restart]: ../../../../Silmaril/SSA/StageLink/Restart/Thms.lean
[forward]: ../../../../Silmaril/SSA/StageLink/Forward/Thms.lean
[fresh]: ../../../../Silmaril/SSA/StageLink/Fresh/Thms.lean
[target]: ../../../../Silmaril/SSA/StageLink/Target/Thms.lean
[suffix]: ../../../../Silmaril/SSA/StageLink/Suffix/Thms.lean
[back]: ../../../../Silmaril/SSA/KrishnaswamiLazyBackOk/Thread/PoolLazyBack/Defs.lean
[least]: ../../../../Silmaril/SSA/KrishnaswamiStageInvariant/Thread/PoolLazyS4Inv/Defs.lean
[unif]: ../../../../Silmaril/SSA/KrishnaswamiFixUnifRuns/Conc/EqUnifRuns/Defs.lean
[hidden]: ../../../../tests/ssa/stage-link/Hidden.lean
[binding]: ../../../../tests/ssa/stage-link/Binding.lean
[client]: ../../../../tests/ssa/stage-link/Suffix.lean
[boundaryClient]: ../../../../tests/ssa/stage-link/Boundary.lean
[audit]: ../../../../tests/ssa/stage-link/Audit.lean
[runs]: krishnaswami-unif-runs.md
[split]: ../krishnaswami-split-s3.md
[stage]: ../krishnaswami-stage-invariant.md
