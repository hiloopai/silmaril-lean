# SSA-v2 · current coverage

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md) wrote
*ssa-v2*. The versioned releases identify his proofs and Silmaril’s additions.
The [28-note reference](release.md#claims-in-the-28-notes) remains
`80df7eaef18731316a51ccf036a32b6eb662b033`.
For λSSA see [Jad Ghalayini and Neel Krishnaswami](papers.md).

**Start with [`Silmaril.SSA.KrishnaswamiCurrent.Thms`](krishnaswami-f590ad4c.md).**
To freeze the exports, use `Silmaril.SSA.KrishnaswamiF590ad4c.Thms`.
The [18 December 2026 guide](krishnaswami-f590ad4c.md) compares the
eleven Lean revisions after `4e6bef02`, gives a runnable client and
distinguishes Krishnaswami's proofs from Silmaril's comparisons.

**Which forward transitions are proved?** In
`SSA.Vf590ad4c.SC.Pool`, Krishnaswami matches a guarded round-pool
step, a continuation and five of the nine kinds of rest-thread move.
A stop requires the renamed thread ID to be private. The
[move and run premises](krishnaswami-split-transitions.md#what-remains-conditional)
still include environment moves, binding and flushing, and preservation
of the stage invariant. Full progress and standard loop uniformity remain open.

For the later notes revision `b8884ccb`, see the **independent**
[StageLink status of §4.15](comparisons/stage-link.md)
([#13279](https://github.com/hiloopai/silmaril-lean/pull/13279)).
It treats feedback and re-entry under explicit hypotheses. The Lean tree
is unchanged from `f590ad4c`. StageLink has its own import and is
outside the author inventory.

**Which soundness theorem applies?**
Krishnaswami’s [second soundness proof](krishnaswami-4648594c.md#two-routes-from-an-equation-to-both-schedulers)
allows `fixUnif` at `false` without a pool uniformity proof.
Exclude `acquire1` at both flags and both equation-to-effect rules
at `true`. To interpret all judgements, also exclude `fixUnif` at
`true` or supply full uniformity there.

**The frozen probe edition.** In
[`Silmaril.SSA.Krishnaswami4e6bef02.Thms`](krishnaswami-4e6bef02.md),
Krishnaswami proves [partial equivariance for known
names](krishnaswami-pe-proved.md), the [probe-chain theorem and
the continuation case of the forward simulation](krishnaswami-forward-guard.md).
The [earlier chain proof](krishnaswami-forward-chain.md) was conditional.
The [original and label-indexed move statements](krishnaswami-forward-s4.md)
remain available. Silmaril’s [worked example](krishnaswami-4e6bef02.md#locate-the-first-table-change)
starts with ordinary reachability. If the last probe takes from the pool side and gives a known
name outside the comparison support, a pool step before the probes
changed an observer-side entry whose old part named it.

The [historical environment objections](krishnaswami-fwd-env-rest.md)
use an earlier state relation. Later hypotheses exclude those
[particular states](krishnaswami-forward-names.md#what-changed-in-the-relation).

**The preceding edition at `eacde6ef`.**
Krishnaswami proves [guarded merge for arbitrary moves and runs](krishnaswami-liberal-sound.md).
Silmaril’s [marked-run client](krishnaswami-eacde6ef.md#recover-the-exact-state)
uses his merge and halt-orbit argument. Given the merge relation,
a recipient prefix and the indicated liberal run, it proves
`DivAt` at the specified observer state. It does not construct
a round of the recipient loop.

Krishnaswami also proves [forward entry, tight-observer simulations,
finite backward reachability and conditional prefix preservation](krishnaswami-unif-forward.md).
See the [three forward relations and independent results](krishnaswami-eacde6ef.md#what-changed-in-the-forward-simulation).
The [obligations at that revision](krishnaswami-eacde6ef.md#remaining-work-in-refinement-415)
include forward simulation of steps and moves and the construction
of successive rounds with the required prefix, resumption and merge.
At [`eacde6ef`](krishnaswami-pe-known.md), Krishnaswami
**refutes** the original partial equivariance claim `PEOk` under
`PEHyp` and derives `GivenTakenOk` from the revised `PEOkKn`.
His later Lean proofs of `peOkKn`, `givenTakenOk` and `givenChainOk`
at `2d0080c6` and `77bedd6d` are outside the `eacde6ef` import.
The guide also dates his proof of the continuation case, his
change to the displayed heap and the subsequent pool-step proof.

**What the counted simulation gives at `710257e1`.**
Krishnaswami [proves backward simulation with pool steps counted](krishnaswami-unif-counting.md)
for a marking `F`. The run theorem assumes that `F` holds, actions
are safe, the outbox is empty and displayed tokens agree at every
reachable source state. The [halt marking](krishnaswami-710257e1.md#does-the-halt-marking-respect-renaming)
satisfies the permutation premise when the permanent names include
the names fixed in the orbit. In [the case of pool steps alone](krishnaswami-710257e1.md#pool-steps-alone),
Silmaril constructs a target with infinitely many marked moves
beside the liberal observer for each admissible binding list.
The source must diverge from a marked entry. Pool steps must
preserve safety and empty outboxes and never reach bottom. See
[what remained at this pin](krishnaswami-710257e1.md#what-remains-for-standard-uniformity)
for the original merge proposal.

**The liberal merge at `6807f849`.**
Krishnaswami [derives the backward entry conditions](krishnaswami-liberal-join.md)
from a first continuation under `PreStart`, fit, freshness and
knowledge hypotheses. He transfers bottom and pool steps to the
merged pool. Silmaril’s [client for autonomous divergence](krishnaswami-6807f849.md#why-the-divergence-proof-avoids-the-failed-move)
uses both results on states already related by `LibJoinX`.
For observer moves, Silmaril [formalizes Krishnaswami’s counterexample](liberal-join-counterexample.md)
to the unrestricted `LibJoinOk`. It satisfies the additional clauses
of `LibJoinX`. The example is unreachable from its plain liberal start.
See [which invariant to use](krishnaswami-6807f849.md#how-to-choose-the-invariant).

**What the earlier entry theorem gives at `2e3b0cdc`.**
Krishnaswami proves the [backward simulation](krishnaswami-lazy-back-ok.md)
for a guarded lazy observer at `292a0645`. His
[first-state theorem](krishnaswami-lazy-back-start.md) then gives a
known, fitting target with infinitely many marked moves. It assumes
`BackHyp`, `BackStart`, a source run with infinitely many marked moves,
and empty outboxes and safe actions at every reachable source state.
Silmaril [supplies `BackHyp` on the standard SC heap](standard-lazy-back.md)
given a named observer and an equivariant result map.
A [single-import client](../../../tests/ssa/cumulative/LazyStart.lean)
shows that the same binding list works for every related target
under the earlier target relation.

Both guards are [obligations of S3](krishnaswami-2e3b0cdc.md#where-the-guards-matter).
S5 can discard them. Silmaril proves [preservation for the stop
check alone](lazy-stop-origin.md) from fitting standard lazy starts.
Adding the learned-name check can [eliminate every observer move](standard-lazy-back.md#when-learning-names-changes-the-run)
even from a fitting start.
The [S5 proof at `2e3b0cdc`](krishnaswami-2e3b0cdc.md#remaining-obligations-at-2e3b0cdc)
covers the steps before resumption. That edition proposed
`LibJoinOk` for the merge after resumption.

The [destroyed-lock example](krishnaswami-pool-lazy-inv.md)
refutes the earlier invariant on a reachable state. Silmaril’s
[prediction theorem](lazy-prophecy.md) and
[initial target construction](lazy-target.md) concern the
[earlier observer](krishnaswami-4648594c.md#what-remains-of-the-backward-simulation)
and retain their own entry conditions.

**Earlier soundness and scheduler results.**
The [version guide](krishnaswami-1eb1e67f.md#which-soundness-theorem)
distinguishes the 112-rule calculus at `f103e7f4` from the
113-rule calculus at `1eb1e67f` and identifies the frozen import.

**What does total typing guarantee?** At `1eb1e67f` Krishnaswami
proves hereditary validity directly. A standard closed total region
that returns the full obligation gives a [total scheduler triple
on SC and non-atomic RA](krishnaswami-1eb1e67f.md#closed-programs).
The derivation theorem **requires full pool uniformity at each
flag enabling `fixUnif`**. The [finite-departure result F0](krishnaswami-1eb1e67f.md#what-f0-proves-about-uniformity)
leaves that hypothesis open. The [earlier scheduler proof](krishnaswami-2cf150ea.md#from-a-typed-equation-to-a-total-scheduler-triple)
starts with threadwise total safety.
See the [comparison at `60339516`](comparisons/decisions-60339516.md)
for decisions 72–75 and the nine rows of refinement §4.15.

**Decision 72 makes runs the meaning of the SC judgement.**
The [release at `945d6214`](krishnaswami-switch.md) gives the new
names and preserves every older spelling. See the [version
comparison](#which-source-files-changed) for effect transfer
and whole-lock acquisition.
The standard SC equation includes possible deadlock.
Krishnaswami changed the order and removed the law exchanging two
acquisitions at `34bc3cf80b02eafb96fb7b0a80c29d796183b95d`.
He proves [all the revised standard laws](#satisfaction-of-the-revised-laws)
at both flags. Silmaril obtains [his joint soundness conclusion](#getting-the-joint-conclusion-from-a-standard-derivation)
for **every standard derivation with the earlier rule table and algebra**, with either definition of
determinacy. Extending the rules to arbitrary semantic premises
raises separate questions about uniformity and total invariance. [Choose the law table and the equality
together](#which-pool-equality) and check [which determinacy predicate
the theorem uses](#two-definitions-of-determinacy).

**RA-R1 is proved for non-atomic release/acquire.** Silmaril’s
[#13121](https://github.com/hiloopai/silmaril-lean/pull/13121)
checks SC validity on runs after erasing RA histories and
proves a framed guarantee on the native scheduler. Krishnaswami
proves [soundness for this interpretation](krishnaswami-ra-erased-runs.md) at
`63e9a0d7` and the [closed scheduler theorems](krishnaswami-ra-end-runs.md)
at `ccc6d3b1`. Silmaril also proves [native total correctness
from either SC lower closure](comparisons/native-ra-total.md)
for closed programs returning the full obligation. See
[RA-R1 and RA-R2](#ra-validity-and-open-observers) for the
rule hypotheses and what open observers can see.

The public baseline of the `60339516` comparison is
[`18379beddc`](https://github.com/hiloopai/silmaril-lean/commit/18379beddc1ac8379a64aab090f4fdc501fd644e).
The [third reading of refinement §4.15](#uniformity-and-loop-simulation)
leaves semantic uniformity open on the standard heap.
See [P1–P5 and the counterexamples to O1–O2](#total-triples-on-runs)
for the limits on total witnesses.

**In the base calculus, S2 fails even with the typed heap
equations if one extra allocator is allowed.** With only the five
built-in actions it fails at the empty table. The [five-action heap
table and both record equations](#remaining-proof-questions) remain
open. These questions concern finite derivations.
The original weakening theorem for semantic validity still holds.

The [nine-row comparison](comparisons/runs-5681a2c5.md) covers §4.15
at `5681a2c5` with a [source update through `94785256`](comparisons/runs-5681a2c5.md#source-only-update-through-94785256).
Its public column stops at `eb5ad388d2`. The [soundness comparison](comparisons/soundness-26b65f27.md)
covers §4.15 and §7 through `26b65f27` with the discard correction
and updated notes through `bef25974`. For later proofs see the
[released congruences](#using-sc-congruence-on-runs) and [effects on runs](#effects-of-derived-sc-programs).

- [Remaining proof questions](#remaining-proof-questions)
- [Sequential consistency (SC), typing, equations and scheduler outcomes](#sc-typing-and-runs)
- [Release–acquire (RA) and compare-and-swap (CAS)](#releaseacquire-and-cas)
- [Original calculus and corrections](#decisions-from-the-text-audit),
  [release checklist](release.md#release-checklist) and [dated kernel checks](checks.md)
- [Public interfaces](release.md#public-interfaces), [worked clients](clients.md)
  and [single-import tests](#check-the-public-imports)
- [Sequential validation across signatures](#validate-a-sequential-rewrite-across-signatures)
  and [native MLIR and heap examples](acceptance.md)

## Which source files changed?

The [eleven forward inventories](krishnaswami-f590ad4c.md#declaration-coverage)
add **1,469 distinct public targets with source locations** to the
preceding inventory. They retain the historical observers, move guards
and stage predicates.
At `f590ad4c` the comparison covers **22,629 occurrences of
22,621 names** in 1,046 source modules. It includes 21,965 locations
of 21,957 names, 228 generated rule declarations and 436 other
helpers. The guide lists the intermediate counts and the separate
public export, client, axiom and replay checks.
The [split check](krishnaswami-split-transitions.md#attribution-and-reproduction)
also compares 259 affected compiler records and 2,347 named proof uses.
The [eight probe and continuation inventories](krishnaswami-4e6bef02.md#why-the-edition-matters)
add 233 public names with source locations to the preceding import.
The [six observer inventories](krishnaswami-eacde6ef.md#what-changed-in-the-forward-simulation)
add 191 public names with source locations and preserve the distinct
meanings of the forward relation at three revisions.
The [step-counting edition](krishnaswami-710257e1.md#verify-this-edition)
adds a marking parameter to both entry conditions.
The [two inventories for the liberal merge](krishnaswami-6807f849.md#verify-the-cumulative-import)
cover the 50-field and 47-field versions of the source invariant.
The [two guarded observer inventories](krishnaswami-2e3b0cdc.md#declaration-coverage)
cover the backward simulation and its entry conditions under the
unchanged 113-rule calculus. For the six earlier [observer inventories](krishnaswami-4648594c.md#audit-each-edition),
the check separates the Lean revisions from the later manuscript.
For changes to the typing and equation rules, see the [comparison through
`1eb1e67f`](krishnaswami-1eb1e67f.md#declaration-coverage).

**Historical joint import through `2cf150ea`.** Use
[`Silmaril.SSA.Krishnaswami2cf150ea.Thms`](krishnaswami-2cf150ea.md).
The [declaration comparison](krishnaswami-2cf150ea.md#declaration-coverage)
checks 20,301 distinct public names with source locations,
226 generated rule declarations and 384 further dependencies.
The [checker](../../../tests/ssa/cumulative/README.md) expands
private and matcher bodies in types and values, follows generated
dependencies and checks recursor reductions. Types and definition
values match after translation. The same import passes the
separate check against the earlier 20,216 names at `1d6c8bd4`.
Preserve the rule table named by each theorem. Section numbers
below refer to the manuscript.

**Closed total correctness.** In
`notes/concurrent/total-runs.md` §10, distinguish the induction
for all rules (P6) from the closed end theorem (P7).

- `591017e03a909f2d0ec8b767a7da46ed71f07c9d` proves
  the [hereditary safety laws](krishnaswami-hereditary-laws.md),
  including frame, sequencing and
  decreasing iteration. `SC.Std.CDerOn.totCl_std` and
  `.totCl_std_lab` derive hereditary validity via the original
  threadwise induction. `SC.CEqRegRuns.totCl` allows the
  equation and the validity judgement to use different exits.
- At `cceab225576adaa4a8a80ed5a6635d20e4a0c04d`, §10.4.1
  corrects the argument on paper. C1 enlarges the reservation,
  C2 tracks thread tokens and held levels, C3 rules out a cycle
  of waits and C4 recovers the framed exit from validity on runs.
  See [how the closed proof uses each step](krishnaswami-hereditary-end.md#how-the-proof-works).
- `2cf150eaba886f3be0bd3ebb420418dd3dac3aef` proves [**P7**](krishnaswami-hereditary-end.md).
  `SC.Pool.TotCl.run_tripleTotal` gives the closed scheduler
  triple from hereditary validity with a supported postcondition.
  Its standard region form is `SC.Std.scTotCl_run_tripleTotal_std`.
  The input has top ceiling, no held levels and empty thread
  resources. The postcondition returns that observation. The
  closure theorem by itself has no uniformity premise.

**Independent Silmaril proofs.** The [pool induction](comparisons/hereditary-end.md)
gives both a closed scheduler triple and nondivergence after any
finite interaction with a named observer. Supply a fitting pool,
known names and a hereditary proof with a compatible stop post for
each live thread. The observer may still move infinitely often.
The client checks these two behaviors together on initialized heaps.

In [the fork and join example G1](comparisons/total-closure-bounds.md#two-standard-heap-programs),
the strengthened zero-cell post **holds in both lower closures**.
It still fails threadwise. [Compare the two original exits](krishnaswami-started-total.md#independent-comparisons-and-clients).
At `25ea5482` Krishnaswami’s exit accepts any contents of the
cell and ignores the lockset. The observation token goes in
the frame. Silmaril’s client includes the empty-lockset
observation in the exit itself. This stronger contract uses
the independent result for fitting inputs with no held locks.

A separate held-lock example with a
missing level refutes unrestricted strengthening in both closures,
even with fitting starts. For read-only regions valid in T↓ on
the standard heap, [a test on the input holding](comparisons/total-closure-bounds.md#the-test-on-the-holding)
allows arbitrary exits. Require starts and either no token or
an allowed ceiling and lockset satisfying `HeldInv`. This includes
distinct levels for distinct held locks.

**Later source revisions.** These change the calculus or extend the
proofs after `2cf150ea`. Names here refer to the author source.
The [rule change and closed corollaries](krishnaswami-eq-effect.md)
at the first two revisions have separate public imports.

| Source | What changes |
| --- | --- |
| `a743ddf4`, decision 72(b) | Both equation-to-effect rules take the flag of their equation, including in the rule set and the one-step judgement. The induction on runs checks the order at each enabled flag. Segment theorems exclude transfer at `true` for the rules and separately for contexts where needed. The earlier theorems retain their earlier rule table. |
| `48b69ab8` · notes through `855e16a9` | [Two closed results](krishnaswami-1eb1e67f.md#two-corollaries-in-the-112-rule-calculus) give a total SC triple and a partial RA triple. `SSA.Va743ddf4` retains both `_noRo` signatures. The new `_noUnif` forms exclude `fixUnif` at both flags and allow partial `roInv`. |
| `0a48f25b`, notes through `6c9229fe` | `TotCl.not_divAt` excludes divergence at a fixed observer state from a fitting singleton with a start and compatible stop posts, under the model hypotheses. `scTotCl_roInvAtR` proves a semantic total invariant inference with starts and lockset-insensitive **exits**. The syntax still concludes partial typing only. |
| `8360033b`, P6 | `CDerOn.soundIn` now takes `ToRunsPart`, and law satisfaction and determinacy at the chosen total relation. Its standard instance still uses threadwise total safety. Instantiating it directly at hereditary validity requires the corresponding standard laws and determinacy. |
| `eae67342`, decisions 77–78, notes only | Pursue the proof of full uniformity. Restore total `roInv` with an exit restriction **after** switching the meaning of total typing. Both are decisions about future proofs or rules at this revision. |

### Direct hereditary soundness

**First induction in the author source** ·
`aa55df56b101537cecd84b3411535fad12ca07fb`, Lean tree
`1a62ff166a140d266b3a9adec333d90c24c56a7f`, notes tree
`4d367d9e46f3e2f60eb8ad25e3e33bfc2015a8a8`.
Krishnaswami proves `SC.Std.detSoundOrderIn_totCl_std` and
discharges the total premise for discard. For determinacy,
`DetConvStart` only needs nondivergence from a fitting start.
`SC.Std.CDerOn.sound_std_totCl` gives **P6 conditionally**.
Besides the enabled-rule uniformity guard it takes
`Ref.TotClLocalEnds` for fork-first and fork-past.

That condition concerns the **local region itself**. At each
allowed environment, part and reservation, `CTotEnds` asks
for threadwise total safety with *some* level assignment,
posts, ceiling and lockset. T⇓ can justify a local tree by
refinement of a tree with threads. P7 only treats closed inputs
and gives an operational triple. It does not supply this local
threadwise premise.

**P6 with just the uniformity guard** ·
`f103e7f4d8610c940e6caaf04c34d377ca9d05e1`, Lean tree
`101f87d7a25ec8ca583e84a8331f8a26674ff4df`, notes tree
`a46cf7e5c3ba3dc5a464c390faf6082f3187b211`.
Krishnaswami removes `TotClLocalEnds` from five theorems.
Two facts explain why the weaker premise suffices.

- With a fitting start, `SC.Pool.TotCl.safeDTot_of_local`
  gives a local tree a threadwise total triple with
  permissive posts. Supply T⇓ with empty stop post, known
  input names, W1, persistent actions, equivariance, no
  invention and no defined empty action. Locality concerns
  the nodes of the tree. Validity on runs excludes faults
  and nondivergence makes induction on steps possible.
  `HasStart.of_join` gives a start for the local part of
  a composite input.
- Without a start there is no run to compare. In
  `SC.Std.totCl_bot_no_start_std`, a whole free lock requires
  two exclusive copies of the same heap cell. The bottom tree
  satisfies T⇓ at this part but has no threadwise total triple.
  Krishnaswami’s Lean example is a **tree**. He gives the
  argument for a local region on paper.

Silmaril’s [local region](comparisons/fitting-local-total.md)
refutes the original `TotClLocalEnds` with one precondition that
admits fitting starts. A pure branch returns on every fitting
input and loops on an admitted input that cannot fit.
`SSA.FittingEnds.totClLocalEnds_iff` gives the
[exact criterion](comparisons/fitting-local-total.md#exact-criterion)
when assertions are arbitrary. Under the stated model laws
every part must admit a start. The repaired fork laws make
no such demand.

Thus `Ref.scTotCl_local_endsS` gives `CTotEndsS` on the parts
used by fork-first and fork-past. In `SC.Std`,
`satOrderIn_totCl_std` proves satisfaction at both flags.
`CDerOn.sound_std_totCl` and `.regT_std_totCl` take only
the enabled-rule uniformity guard. They use `SemIn`.
Through `488dd80e`, the default `CJudg.Sem` still uses
threadwise total safety.
In `total-runs.md`, §10.7 (P6) reflects this proof.
Section 9 still lists the older extra premise.

At `cb95f52ceb86e61b691bc53e65c265988910891c`,
`invariant-safety.md` §7.12 proposes reserving `SafeLvl`,
`ValidLvl`, `SemLvl` and the suffix `_lvl` for the threadwise
reading after the switch. This is a **manuscript plan**.
The notes tree is `eae6b3daa204b1cb46197c9eafa8858257e245e6`.
The Lean tree is still that of [`488dd80e`](#uniformity-and-loop-simulation).

**The switch in the author source** ·
`1fa142a65bbc71a2af6027c6ee2c1b26ea4eb172`, Lean tree
`dbf6eaa6d063ba7b3c85ebf5bd982ee4b632ed23`.
Here `CJudg.Sem` and `SC.Std.CDerOn.sound_std` use T⇓.
Use [`SSA.TotalMode.SC`](krishnaswami-total-mode-sc.md) to
select this reading on the earlier 112-rule judgement.
The two T↓ corollaries (R9) now call `sound_std_lvl`.
In [the RA interpretation](krishnaswami-ra-total-mode.md),
Krishnaswami gives both readings of total validity after
erasure to SC. His native RA scheduler theorem at this pin
still uses the level proof. See [the separate native
guarantees](#ra-validity-and-open-observers).

At `cca8a962e129308e1466db1fc2d63aa56455f8c2`, notes tree
`48720f0d7d9dd2b63ec8c795f540fa0eb7bf4008`, the Lean
tree is unchanged. In §10.5 Krishnaswami leaves `roInv`
partial. At a part without a start, run comparisons are
vacuous. T⇓ can still require a witness for the strengthened
exit. The argument that discharged the two fork laws does
not supply this witness. Decision 78 remains separate from
the change to the meaning of total typing.

**Silmaril refutes this inference for the earlier T⇓**
on the standard heap in [#13218](https://github.com/hiloopai/silmaril-lean/pull/13218).
One input admits a start. At the other, destroying a free
lock replaces it with an inner lock at the same name. The
strengthened exit would require the part to equal both
cells. It ignores the lockset. The original contract is
threadwise total and the program has unit effect on runs.
No region implements the strengthened contract in T⇓.
This leaves the published partial rule intact.

In `SSA.NoStartRO`, `AdmitsReturn` asks for a result accepting
the unchanged holding only at inputs satisfying both the
precondition and the invariant that admit no fitting start.
Assume hereditary validity, read-only behavior on runs,
an exit that ignores the lockset and the model hypotheses.
Then `strengthen_below` and `strengthen` give T↓ and T⇓
for every frame. See [the necessity criterion](comparisons/no-start-ro.md#the-missing-return-condition)
for the extra requirements on the invariant, deposits and
levels in `strengthen_iff`.

**Decision 78 after the switch.** At `5f8fd950`, Krishnaswami
[guards each stage of T⇓](krishnaswami-started-total.md) by a fitting start. Without a start
the requirement reduces to name support. The [revised
inference and rule](krishnaswami-1eb1e67f.md#which-soundness-theorem)
require lockset-free exits in total mode. The invariant may
depend on the lockset. In partial mode the invariant must
ignore the lockset. The earlier counterexample and the
new theorem use different definitions of T⇓. The
[comparison on the same inputs](krishnaswami-started-total.md#independent-comparisons-and-clients)
proves that the guarded relation admits this strengthened
contract. Separation at a single fitting standard part remains
a distinct question.

### How the author chose the total mode

**Decision 76** · `f8ab18d15403a6456758b9c69c5b62401c00c94d`
(notes only). Krishnaswami chooses the hereditary closure T⇓
for the total mode, superseding decision 73 and settling QT7.
The Lean tree is unchanged from `773b1808`. Its default total
mode still uses `scTot`. Distinguish two issues in the
decision’s rationale. A region equation **does** preserve
pointwise T↓ by `SC.CEqRegRuns.totBelow` at `1d6c8bd4`.
Whether T↓ survives the other rules of a calculus with
subsumption is a separate question. [Two inputs at one ceiling
with a common post](comparisons/equal-ceiling-union.md) already
exclude **one shared** upper tree. Silmaril’s independent
[proof of X5(c)](comparisons/acquire-choice.md) excludes
every upper tree at **one input** for acquisition and sequencing
in a thread model with a two-case lock invariant. The standard
formula grammar lacks that disjunction. The pointwise rules for
that grammar remain open.

**Subsequent source results.** These revisions extend the
`60339516` comparison. Names in this list are relative to
Krishnaswami’s source namespace `SSA`.

- `773b180849813a2c6b48645439f8c85c8ed5727a` adds
  [`SC/Thread/PoolEnvHeap`](krishnaswami-pool-env-heap.md). Under W1, action locality,
  safety and freshness, `Step.valSwap` uses (V) to change
  the observer’s heap by a permutation fixing the owned keys.
  The same pool step and fresh choices work. The set of names
  made known may change. This is a single-step result.
- `65c6efbd780080efc293bff9c46334581a70db0b` adds
  [`SC.Std.CDerOn.reg_std` and `SC.Std.CEq.ctxEq_std`](comparisons/krishnaswami-partial-ro.md) with
  just the enabled-rule uniformity guard. The latter takes a
  **region** equation at either flag and gives
  `Pool.Fill.CtxEqRuns`. The segment names retain their
  acquisition restriction.
- `1d6c8bd434038c55485d537832a945dc6a7d673c` proves
  [R3–R5 and R7–R9](krishnaswami-total-routine.md) of `total-runs.md` §10.7 for **T↓**.
  `SC.Pool.TotBelow.run_tripleTotal` gives the closed SC
  scheduler triple with a supported post and a nonempty formula
  type, using equivariance, W1, no invention and I0. Start at
  top ceiling with no held levels or thread resources. `SC.Std.CDerOn.sound_std_totBelow`
  and `.sound_std_totBelow_lab` first obtain threadwise
  totality. This route does not require closure of T↓ under
  arbitrary semantic rule premises. The new laws include
  return, consequence, frame, extending the reservation,
  forgetting and preservation by a region equation.
- `12242df180af321273d204bbcc9244e76ee25613` clarifies the
  **common post** of X5(b) and proposes a held-lock example.
  For T⇓ the induction must replace threads justified by
  refinement **before** advancing a pool by steps. An arbitrary
  step need not preserve their witnesses. This correction and
  the link update at `a5d71297` leave the Lean tree unchanged.

**Source through `60339516`** ·
The [version comparison](comparisons/decisions-60339516.md)
separates the new whole-share grade (`ff77e904`), script and
token proofs (`289d585a`, `e305ed93`), the partial-only invariant
rule (`ddf4dcc1`) and the [two totality relations](krishnaswami-total-closures.md) (`18441d55`,
`60339516`). For an earlier public name, use the hypotheses of
its linked release.

**Infinite runs** · [Krishnaswami’s D4 at `4a624ed5`](krishnaswami-rename-run.md)
reserves names from any infinite set without losing infinite
marks or divergence. See `Silmaril.SSA.KrishnaswamiRenameRun.Thms`.

**Token separation** · `efc4d371f26243b144b542219110dfae3b6fc4c4`,
Lean tree `662b297f931367bdcbcf13463ee7fd9a5637e4da`.
Import [`Silmaril.SSA.KrishnaswamiPoolSides.Thms`](krishnaswami-pool-sides.md)
for his symmetric invariant and (F⁺).
The link edit at `cbfc68dadb4d29cbc0319a55f3455b379d714530`
preserves this tree.

**Change of Lean names** · `945d621412185caf8742b5dff0f7ac512a6180b3`,
Lean tree `c59a364a5df12d0a459d32b953497abd1130f7a8`.
In [`Silmaril.SSA.KrishnaswamiSwitch.Thms`](krishnaswami-switch.md),
`SSA.V945d6214` provides [108 names](switch-names.tsv)
for Krishnaswami’s earlier predicates and theorems.
The source types and definition bodies agree after renaming.
Unless a section specifies this namespace, use the names of
the release cited there.

**Decision 72 in the manuscript** · `8f8ab9a13a7dcc8efa26612c9f074a36c7fd6642`,
notes tree `918c185dd62b9286cbbcccceb5a31831248d022c`.
Krishnaswami records decision 72 in `lab-assertions-fork.md` §9
and updates eight concurrent notes (`README`, `equations`,
`invariant-safety`, `lean`, `model`, `refinement`, `syntax` and
`theorems`). In `theorems.md` §6.3,
T1r–T4r are now the default. T1–T5 retain their historical meaning.
The names in `invariant-safety.md` §7.12 were proposals at this
manuscript revision.

| Decision 72 | Rule tables and public hypotheses |
| --- | --- |
| (a) Partial safety on runs, total safety thread by thread, effects on the run order in both modes. Both equation flags compare pools on runs. | In `SSA.V945d6214.Ref.CJudg`, use `Sem` for the former [`SemOrder`](#getting-the-joint-conclusion-from-a-standard-derivation). `SemRunsSeg` and `SemSeg` both use segment effects. |
| (b) Either flag at equation-to-effect transfer | Through `2cf150ea` the source constructors use `false`. See [the later rule change](#which-source-files-changed). Silmaril’s [`sound_extended`](comparisons/run-effect-rules.md#choosing-an-entry-point) admits partial subsumption and outer total transfer with checks on the enabled steps. Total transfer retains the receiver's own total typing. Adding it alongside unrestricted total `roInv` breaks soundness by [G1](comparisons/total-invariant-on-runs.md). |
| (c) Whole-share acquisition promises only nonblocking | [Krishnaswami’s `CEffRegR.acquire1`](krishnaswami-acquire-full.md) yields `Fx.nbOnly.both δ` at continuation effect `δ`. The [standard algebra at `ff77e904`](krishnaswami-step2.md) assigns `Fx.nbOnly` to the generator. The earlier SC and the atomic algebras assign `Fx.none`. |
| (d) To discard a tree, require `∃ e, c ≤ ret e` | Read-only permits refinement of bottom. [Krishnaswami’s `roEndsTot`](#from-totality-to-read-only-discard) supplies the return bound for total read-only regions. |

At `8f8ab9a1` the manuscript listed a partial-only invariant rule (Q),
the [choice of determinacy predicate](#two-definitions-of-determinacy)
(Q2), [totality on runs](#total-triples-on-runs) (QT2–QT4) and
the choice of a default partial RA reading (QT5) as design questions.
The [RA-R1 interpretation and closed guarantees](#ra-validity-and-open-observers)
were already proved. Decisions 73–75 select pointwise total
witnesses (QT2), restrict the rule (Q) and choose inductive
`DetR` (Q2). Decision 76 later answers QT7.

**Third reading of uniformity** · `6c4d10a5469c7167da77163bcb62081540d55578`,
notes tree `0d9db3b3d807fe41590e2dd2ce5a57618ba27627`.
Only `concurrent/refinement.md` §4.15 changed from `cd7d3314`.
Both `6c4d10a5` and `8f8ab9a1` keep the Lean tree at `cd7d3314`.

**SC release** · `cd7d3314710bc0bb2a140bbb4a6c12b79718d731`,
notes tree `e06ca2687eb5f1aee50d850de96ef7bc9739a46d`.
Krishnaswami revises refinement §4.15, equations §4.11, the
concurrent overview and the Lean guide. The [SC delta from
`ccc6d3b1`](delta-tok-named.tsv) adds `SC/Thread/PoolTokNamed`
and `SC/Std/TokNamed` to the SC root. Import
[`Silmaril.SSA.KrishnaswamiTokNamed.Thms`](krishnaswami-tok-named.md)
from [#13154](https://github.com/hiloopai/silmaril-lean/pull/13154)
for all seven declarations. The source Lean tree is
`a78f4c0ee3d5accdd93d6d7d599a0c3f19bacc8a` with 884 source modules.
This increment leaves the RA files unchanged. Through `488dd80e`
the only edit to either new SC file is the addition of
[three token-key theorems](krishnaswami-pool-sides.md) at `efc4d371`.

**RA release** · `ccc6d3b1faa9648dbc227b94780c371d2d76cc27`,
Lean tree `7c636dd34babce1e6022a6b21e57425b943d95f6`,
notes tree `133765e72bc84fde2b97951b9ee97e6d2de2d4de`.
The [RA delta from `d92c7ea6`](delta-ra-end-runs.tsv) covers
13 paths, including the new
`RA/AdequacyRuns` and five reworked proof modules. The `SSA`
root reaches 882 modules. The [RA layer](krishnaswami-ra-end-runs.md)
covers the 111 imports of `SSA.RA`. The revised notes record
the proof in §5.2 of `total-runs.md`, the RA and concurrent
overviews, the Lean guide and the theorem list. Of the six RA
proof files, only `AdequacyRuns` differs at `488dd80e`. See
[the changed hypotheses](#ra-validity-and-open-observers).

**Earlier RA plan** ·
`d92c7ea60350d4e818fe68f39d23bc43f1a14b41`, notes tree
`cac87dd0c9d5674af813ec2d1aee886a9be4819d`.
This commit adds only the [RA scheduler plan](#ra-validity-and-open-observers)
in `total-runs.md` §5.2. The O1 and O2 discussion in §4 is unchanged.
Between `63e9a0d7` and this plan the only new Lean module is
[`SC/Thread/PoolTotLevels`](delta-pool-levels.tsv) (X4) at
`95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
That revision, the link update at `741ca84a` and the RA proof plan
at `d92c7ea6` have the same Lean tree
`9a64cc33849163d464f71b0592f054e428125813`.
Its `SSA` root reaches 881 modules. This counts **source imports**.
The releases through the plan cover the seven new proof modules
since `8d7296f6`. They preserve the earlier APIs.

Of the five other branch tips checked on 17 December 2026, three
and the `RA-basic` tag are ancestors of `ccc6d3b1`. The three
proof modules added on [`m4`](comparisons/soundness-26b65f27.md)
have identical bytes here. The alternative
[`pool-table` model](comparisons/revisions-dec16.md) has one
separate commit. Its ownership tests differ from the default
scheduler with run tokens.

The [RA increment at `63e9a0d7`](delta-ra-erased-runs.tsv)
adds `RA/SafetyRunsErase` to the 879-module source closure.
The [increment at `2a6dc9b0`](delta-total-runs.tsv) takes the
Lean import closure of `SSA` from 874 to 879 modules. Only the
generic and SC roots change among the older modules.
In the 46 notes, Krishnaswami updates the concurrent overview,
Lean guide and proposal for total triples.

At `8d7296f6` in `notes/concurrent/`, Krishnaswami corrects the rule assumptions
in `README.md` and `equations.md` and those of the heap example
in `theorems.md` and `total-runs.md`. The other two edits are in
`lean.md` and `refinement.md`. The notes tree at `8d7296f6` is
`89c01c04fd1f0d3f247dfd6518d6412a29027b84`.

From `b0560279` to `8d7296f6` the only change under `lean/` is
`tools/used_modules.lean`, added at `2e09cf2a`.
In refinement §4.15 Krishnaswami reports **105 modules** used
by the selected old and interim theorems but unused by the
selected theorems on runs. This counts dependencies of
declarations in types and proofs. Other theorems can still use
those modules. Repeating the comparison at `65c6efbd` with
`tools/used_modules.lean` gives **104**. Of the 899 modules
imported by `SSA`, 401 contribute to the selected new proofs,
444 to the old and interim ones. The note’s count of 892 imports
matches `ddf4dcc1`, before the seven totality modules.
The atomic triple uses none of the 104. The public APIs remain intact.

## Remaining proof questions

**Base §4.11 and theory §1.9 assert two derivable label equations.**
Both passages are unchanged from the 28-note reference.
The endpoint typings and semantic equalities hold. The missing step
is a finite derivation in the original calculus from arbitrary proofs.

| Claim | Exact target |
| --- | --- |
| Meet | From `eqLab L t u M` and `eqLab L t u N`, derive `eqLab L t u (M.meet N)`. Meet takes the **union** of entry domains at an arrow. [Disjoint minimal heaps](../../../Silmaril/SSA/RecordBasis/README.md) suffice to test failure. |
| Existential | From `eqLab L.wk t.wk u.wk B` in the witness context, derive `eqLab L t u B.ex` outside it. [One entry and one unrestricted exit](release.md#outstanding-statement-checks) suffice. The remaining witness sorts are location, value, thread id and lock. |

**[A positive meet rule and a smaller test](comparisons/rooted-meet.md).**
Silmaril proves `SSA.RootedMeet.meet_of_numerals` at one arrow with the
five standard actions and an empty equation table. At each input,
following pointers from a common root must reach one number in all
left heaps and a distinct number in all right heaps. Paths can be
arbitrarily long. For general predicates, if the environment and
argument together support at most one name on the unknown domain,
`meet_iff` selects residual heaps by two edges of common-frame
compatibility. One equation on **all** selected heaps is still
needed. Two names can defeat the two-edge test, and even with one
name the test can retain the entire union.

**The general weakening route fails with an empty equation table.**
[Silmaril’s S2 counterexample](comparisons/inline-independence.md)
uses an isolated allocation. Its unshifted equation is derivable.
After adding one unused address both endpoints still typecheck and
their meanings agree. At fresh inputs no derivation compares
them at any unit-return exit. `SSA.BasePreservation.InlineModel`
also gives separate failures for label equations and for both
typings, which lose determinacy. Parameterized replacement is
a sound strict extension at this table.

Krishnaswami’s **printed** signature in §1.1 also requires the
heap equations of §§4.7–4.8.
[Allocation congruence](comparisons/allocation-congruence.md)
uses `allocNew` alone to recover **all four** weakened inline
judgments. In the printed heap table, `heap_fresh` lifts
equations about the continuation checked only at fresh replies.
The empty-table result settles the [fresh-address test](comparisons/base-isolated-cell.md)
for that instance. There are two distinct questions at the printed table.

- **All allowed signatures.** [One extra allocator refutes
  weakening](comparisons/signature-weakening.md). Its contract
  leaves the stored value unspecified. All five built-in contracts,
  typed heap equations, vector replacement, meet and hiding are
  available. Adding an unused location loses both equations and
  both deterministic grades. Specifying the stored value restores
  these four judgments.
- **Only the five built-in actions.** [Recursive heap producers](comparisons/base-heap-weakening.md)
  need no bound on feedback, no visibility of the result and no
  constraint on choice if replacement producers omit inhales.
  `SSA.HeapWeakening.failure` localizes any failure to a replacement
  that admits all three premises at every substitution. Its old exit
  allows a name visible only in the larger context. The producer has
  an inhale outside parallel nodes, and either an inhale offers new
  names or some enabled input admits an isolated output. The collision
  in the exit assertion need not be reachable.
  [Ghost lowering](comparisons/base-heap-ghost-lowering.md) handles
  more producers, including some with unconfined inhales. The
  replacement proof keeps exact input and `NoChoice` per private
  witness. Under a determinate exhale, the separate indexed
  **region** equation covers unions of exact inputs. General
  hiding in a label equation is still open.
- **Other sufficient tests.** For [finite producers
  with functional observations](comparisons/base-observation-congruence.md),
  `of_typing` uses one typing at the fresh exit and the uniqueness
  conditions of replacement. Separately typed allocation expansion
  suffices under any caller substitution. No alias test is needed.
  `Checked.weaken`, `meet` and `ex` apply the path restriction at
  transported replacement sites. General weakening and both
  record rules are still open.

**Which direction fails?** [`VisibleModel.meet` and `.ex`](comparisons/base-visible-model.md)
show that the interpretation refuting S2 validates both record
rules. It also rules out the same distinguishing write at every
uniformly visible trial. In
[`SSA.RecordObstruction.Inline`](../../../Silmaril/SSA/RecordObstruction/Inline/Thms.lean),
`meet_iff` splits the interpreted equation into two tests.
`hide_iff` uses exactly the translations and frames chosen
before the witness enters scope. The premise passes every such
test, for **any** witness sort. Acceptance supplies no derivation.

**The converse of the printed hiding rule is false.** At the
empty table `opening_fails` derives `eqLab L t u B.ex` and
excludes every proof of `eqLab L.wk t.wk u.wk B`, even though
`B` ignores the extra address. Opening can introduce new key
expressions. This explains why proving the semantic equivalence
in both directions does not prove a syntactic equivalence.

For exact smaller targets,
use [`RecordBasis.all_failure_iff`](../../../Silmaril/SSA/RecordBasis/Witness/Thms.lean).
Existential hiding fails in some context iff binary meet fails
on disjoint minimal heaps or hiding fails the narrower
[`AmbiguousFailure`](../../../Silmaril/SSA/RecordBasis/Witness/Defs.lean)
test at a base witness sort. On each minimal input all witnesses
lie in one orbit under permutations fixing the environment,
argument and heap. Even after adding the witness to the
environment some argument name is missing, and a compatible
heap admits a different argument.

The empty-table results fix `Std.specs` (read, write, allocate, free, scheduler
choice), `HeapTypicality.effects`, an empty region axiom table and
all 123 base rules on an infinite name type with decidable equality.
A [weaker allocator](comparisons/base-insertion.md) or an
[extra action](comparisons/base-extra-action.md)
refutes wider structural claims. A failed retyping under these five
contracts can still [admit the equation](comparisons/stage-isolated-observations.md).
The [S2 reduction at `c0daf590`](https://github.com/hiloopai/silmaril-lean/blob/c0daf59066ee4490e31dc4d7aa3f9cb1daafd676/Silmaril/SSA/BasePreservation/IsolatedCell/Thms.lean#L91-L94)
and [record corollaries at `77d14af9`](https://github.com/hiloopai/silmaril-lean/blob/77d14af9c8d888a964919257fd48093f1f2d4aa5/Silmaril/SSA/BaseRuleRepair/Protected/Thms.lean)
give no converse from the records to S2. The threaded calculus
takes the record equations as rules.

**What happens under an unused generator?** The
[worked client](../../../tests/ssa/InlineOpening.lean) uses
`DiscardName.close_eq` with the two shifted typings. Both regions
with unused generators are provably equal. Open the generators
at a fresh location and their bodies have no derivable equation.
For the physical choice of implementations, `DiscardName.of_wk`
recovers the original **total, deterministic, nonblocking** grade
under an unused generator. It needs only total nonblocking typing
of the weakened body. That body has no derivable deterministic
grade at its ordinary weakened entry, even in partial mode.

```sh
p=Silmaril.SSA.BasePreservation
lake build --wfail +$p.DiscardName.Thms +Silmaril.SSA.RecordObstruction.Inline.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/InlineOpening.lean
```

Use the [record checklist](release.md#base-19-record-equations) to
choose between input conditions and tests on the premise proof.

- [Partial effect grades cannot separate a meet](../../../Silmaril/SSA/RecordEntailment/Grade/README.md).
  Given the two derivable equations, every model closed under the
  123 rules accepts the same partial grades for both labels on
  every subdomain of the union at the original exits. For hiding,
  `Closed.ex_grades` still needs typings in the witness context.
- [Clients that forget input data](../../../Silmaril/SSA/RecordEntailment/README.md)
  can use `SSA.RecordEntailment.meet` or `.ex` with arbitrary premise
  proofs. Both clients share an entry map. Give it a section for each
  premise and check the entry condition on the handler records. The
  round trip recovers the handler input. It may discard the caller’s
  private address.
- [An observation block after a fresh action](comparisons/observed-block.md)
  can be moved out of the continuation, even when `opFresh` is
  indispensable. For an isolated producer of this form,
  `ObservedBlock.isolated` checks the allocation keys of the block
  alone. The equation still uses the original producer. For the
  [inline spelling](comparisons/inline-loss.md), **no total
  continuation** can restore the one-name replacement premise
  at the stronger exit. The shifted equation remains semantically
  valid. The [independence proof](comparisons/inline-independence.md)
  excludes **all** derivations of that equation.
- [When every live fresh address is visible](comparisons/base-visible-addresses.md)
  in the reply or at an old key, use `Visibility.fresh`. Given the
  ordinary total nonblocking trial, it suffices to find an equivalent
  program on the fresh inputs with a **partial** typing at the
  stronger exit, of any grade. `Visibility.promote` constructs a
  total representative. [`PointerFlow.typed`](comparisons/base-pointer-flow.md)
  supplies the typing for checked code with no incoming pointer
  to a protected address on entry. Inhales may discard arbitrary
  witness components. The check can be applied at each replacement
  to derive weakening and both record equations.
  [`WitnessPrograms.fresh`](comparisons/base-witness-programs.md)
  even allows the partial implementation and its comparison to
  depend on an existential witness of any sort. Fix the stronger
  exit **before** introducing the witness. No pure selector is
  required. The unrestricted visible case remains open.
- [Finite heap code with functional observations](comparisons/base-observed-heaps.md)
  can pass even when an alias violates the promised exit.
  `HeapTypicality.Observed.fresh` constructs a staged implementation
  from the trial and a backward check of **safety** on aliases.
  Check this condition and the path bounds at each replacement
  to derive both record rules. A live pointer example needs
  `opFresh` and cannot be retyped directly, even in partial mode.
  The construction does not traverse existing label calls, loops,
  parallel programs, inhales or exhales in the producer.
- [Passing observation witnesses to recursive labels](comparisons/base-observation-relays.md)
  covers cuts where a pointer survives freeing its cell. Use
  `ObservationRelay.Checked.weaken` for S2 and `ObservationRelay.meet`
  or `.ex` for the equations. Check each replacement in the premise
  proofs. The intermediate cuts may depend on the witness.
- [Hiding across transitivity](comparisons/label-cuts.md) permits
  witness-dependent middle operands and discarded addresses.
  For pure endpoint bodies compare handlers on actual replies.
  For two effectful links, overlapping interfaces and record proofs
  can suffice. A standard-heap example excludes compressing two
  valid stoup congruences into one at **any** interface.
- [Name forwarding](../../../Silmaril/SSA/LabelHandoffs/README.md)
  handles stoup cuts, loops and transitivity. Use `meet` and `ex` for
  proofs in `Flow`. At the required transfers the next argument carries
  all names of the current one. No named cell is needed.
- [Owned cells](../../../Silmaril/SSA/EntryExchange/README.md)
  that hold or can temporarily store missing names suffice with arbitrary
  premise proofs. [Reversible packing](../../../Silmaril/SSA/EntryRetractions/README.md)
  cannot always reduce the remaining inputs to this case. Only the
  auxiliary round trip at the bare stoup is ruled out.

### Uniformity and loop simulation

**Pure map.** On the revised standard heap,
[`fixUnif_runs`](comparisons/ranked-derivations.md) takes four partial
typings and a **derived** commuting square. No name guard is needed.
For a **semantic** square, Krishnaswami proves
[guarded uniformity](comparisons/krishnaswami-fix-unif-runs.md).
Without that guard, a child may outlive a round and hold a name
that the map drops. The only open test is forward inclusion of
infinitely many marked observer moves. [Two inputs with the same
image](comparisons/same-image.md) agree on divergence at every
endpoint, even in a known, sound pool with peers. For all five
comparisons it suffices that arbitrarily late batches of source
rounds join all children before returning or stopping. In particular,
a fork-free source works even if the target and exit fork.

Children may also stay live forever. On the standard heap,
[recurrence up to renaming](comparisons/recurrence.md) suffices.
`Std.unif_of_recurrent` checks the projected loop. For
`Std.infs_same_image_of_recurrent`, either receiving pool
can supply recurrence. From every reachable position, each
infinite internal path must revisit an orbit of the whole
configuration arbitrarily late. The reservation may still grow.
[Finite lock signals](comparisons/lock-budget.md) show why
arbitrarily long prefixes alone do not suffice. With a detached
child, one input allows every finite number of marks but no
infinitely marked run. Another input allows infinitely many
marks. Every semantic square on that source sends the inputs
to **distinct** images, so the example still satisfies uniformity.

**The script argument in §4.15.** At `8f748f17` Krishnaswami
proposes recording the rest of a run as a script of observer moves
starting **at each round**. Names shared with earlier children
can already be known there. Match rounds in order and join the
matches into one infinite run. The argument still needs to show
that a forgotten name cannot escape to the script, including
through a lock, and that the chosen parts continue to fit.
At `8d7296f6`, equations §4.11 and the concurrent overview
identify this as a hand proof with two unchecked steps.
At `cd7d3314` he identifies a third problem. A newly created
table entry can mention a secret in its **immutable formula**.
Renaming an observer’s memory cannot change the formula. This
invalidates a step of the argument in general.

In the [SC token and renaming proofs](krishnaswami-tok-named.md),
`Std.tokNamed` bounds the **support of the tokens**
of a satisfying part by the formula’s support (F).
`Std.heap_valSwap` preserves compatibility when a renaming
fixes the heap’s keys (V). Neither bounds pointer values by
the formula.

The third reading at `6c4d10a5` (§4.15, lines 3832–3965)
changes what a script must preserve. Its T0–T5 are separate
from the [invariant-safety tests in §7.14](#two-definitions-of-determinacy).

| Correction | What a proof must account for |
| --- | --- |
| D1 · Disclosure | At **each** reachable state an observer may obtain a token through a chain of free locks or stopped threads. E2 asks whether the source round must first have received the secret. |
| D2 · Repair | Restore the original name **before** the move that makes the payload accessible. Releasing one lock can give a sibling access to a second lock. |
| D3 · Table | Omit entries created by the rest after the **start** of the round. Cutting at feedback can require creating an already known id. Prove that the round cannot acquire tokens for the omitted entries even after its result goes out. |
| D4 · Fresh names | One infinite run may use every name. Keep infinitely many marks while choosing all newly created names from a prescribed infinite set, one step at a time. One finite permutation need not suffice. |

For D3 the manuscript proposes **T0** in two forms. Before
any result from the selected side, (F) should separate the
tokens for entries created by the two sides. Across a result
the proposed one-way separation also uses (F⁺). Two parts
satisfying one formula must have tokens for exactly the same
entries. These are the keys of handles, run tokens and lock cells.
Names appearing only inside a token’s formula are excluded.
The table in the third reading says the symmetric case is in
Lean. The closing proposal says it is pending. Neither
`6c4d10a5` nor `945d6214` contains `PoolSides.lean`.

**Krishnaswami proves [the symmetric case and standard (F⁺)](krishnaswami-pool-sides.md)**
at `efc4d371`. In his `SC/Thread/PoolSides.lean`, `Sides.reach`
takes (F), W1 and an initial sides invariant. It requires **every**
thread at a return leaf in **every** reachable state to have an
initially known id outside the selected side. Both sides can
grow by fresh ids. In `SC/Std/TokNamed.lean`, `Std.tokSame`
proves equality of the token key sets (`Pool.TokSame`).
One-way separation across a result remains a separate claim
at that source revision.

[Silmaril’s path proof](comparisons/round-sides.md) traces the
actual creators on each side. It proves both exclusions up to a
selected return and one-way exclusion through returns in valid
rounds. In an arbitrary pool, [`SafeReceipt`](comparisons/round-sides.md#why-the-return-matters)
checks the postcondition when the **observer** takes the result
and run token of a fresh child on the selected side. The child's
postcondition must exclude keys created by the other side.
For a standard formula, `tokens_equal` identifies
the entire token component of two satisfying parts.
[`standard_cut`](comparisons/round-sides.md#starting-at-a-reachable-cut)
restarts the one-way invariant at any reachable state of a valid
round. Select any known ids there, including the main thread.
The sets of created entries start empty at the cut.

For the earlier scripts, Silmaril proves [recording, cutting and replay (T1–T3)](comparisons/pool-scripts.md).
It joins a compatible reading to the recorded siblings, retaining
the observer's original marks. At each reached cursor it
[recovers both finite histories](comparisons/pool-scripts.md#exact-histories-at-a-finite-prefix),
including sibling moves visible only to the selected pool.
[Named finite and infinite scripts](comparisons/named-run-scripts.md)
are realizable exactly when the initial names, those the observer
makes and those it receives suffice at every position.

For [T4 on the standard heap](../guides/ssa-round-names.md),
a known name missing from the target round can reach the outside
on the source only from an initial table payload or an earlier
outside deposit, even for potential disclosure through a chain
of acquisitions and joins. Silmaril’s [cache example](../guides/ssa-round-receipt.md)
in [#13152](https://github.com/hiloopai/silmaril-lean/pull/13152) shows why this supply does not imply receipt on the given
source schedule under fixed-start coverage. With uniform
comparison, `leR_took` forces receipt if another fitting test
removes the supplies and preserves the observable publication.
`repair_path` restores a payload given a share and a route
through free locks. These tests alone do not supply a timely
repair at every change of access.

[Literal E2 fails](../guides/ssa-round-disclosure.md) even with
identical projected rounds. The source can unlock access to an
old payload before returning or receiving the forgotten name.
The [later chain theorem](krishnaswami-4e6bef02.md#locate-the-first-table-change)
requires a final take from the pool side. The stopped thread
in this example retains its initial entry until the final join.
[Removing cached supplies](../guides/ssa-payload-swap.md) from
a good, finitely supported table requires covering every copy
and preserving the immutable formulas. Realizing that edit
during an execution needs additional permissions.

[Krishnaswami’s D4](krishnaswami-rename-run.md) restricts all
newly known names to an arbitrary infinite set. The successive
finite renamings agree on earlier known names. The theorem
preserves existence of infinitely many marks or divergence.
It needs neither no-invention nor disjointness of the infinite
set from the initial reservation.

At `efc4d371`, Krishnaswami revises E2 by changing prior
supplies first. He argues that on a tail of silent returns the
loop is bottom, addressing the case split for `divAt`.
Joining the schedules and passing to their infinite limit (T5)
remain unfinished. Silmaril’s divergence proof above is
independent of the script.
The source theorem retains `hU`. The proposed generalization
with (F), (F⁺) and (V) leaves the requirements on `own` in (V)
unspecified.

**Independent sufficient condition in
[#13151](https://github.com/hiloopai/silmaril-lean/pull/13151).**
Given the standard heap body equation, [a well-founded rank on
inputs and parts](comparisons/contact-descent.md) can establish
`Founded` at the initial entry. Track a finite set covering the
private input names. The rank cannot increase on a return or a
renaming fixing the parameters. It must decrease when a return
adds a tracked name. In `SSA.Designated.SC.Std`, use
`founded_of_contactRank` and then `unif_of_founded` for all five
observations, including infinitely many marks on **one run**.
Children may stay live indefinitely. The laws (F) and (V) supply
no such rank. **Unrestricted standard pool uniformity remains open.**

**[Krishnaswami’s finite cuts](krishnaswami-pool-rounds.md)** ·
`488dd80e56e92af0a1f7b2bed52e6e11b609dd8e`, Lean tree
`9ef83af161d683b2b2eb8bf1a3b3334f06bf8c44`, notes tree
`7440f541e1898430b6bbbfa0a1f66535d8834c86`.
Import `Silmaril.SSA.KrishnaswamiPoolRounds.Thms`.
In `SSA.SC.Pool`, `RoundAt` relates a loop state
to a state of one round. The environment resumes the loop
and can contain children of earlier rounds. `Rounds.reach`
advances all these readings along a finite run with the
same starts. At feedback, `RoundAt.ret` recovers the full
result with its names known. No name-preservation premise
on a projection is needed for that step. This proves the
finite cut (S1) using the data of (S0). This header does
not transfer an infinite marked run to the projected loop.
Krishnaswami's [thread colours](krishnaswami-pool-colours.md) at
`e274cab7fdcc7258dbd1e2fc2fb546ba56e51269`
assign threads to disjoint readings. His [infinite sequence theorem
(L0)](krishnaswami-sys-seq.md) at `25ea5482` identifies a marked
infinite run with one sequence of transitions marked arbitrarily
far along it. The two imports are separate from `2cf150ea`.
Section 4.15 describes a remaining obstacle. A surviving
child can allocate a location after the other execution
already knows the chosen name. A fresh allocation must avoid
known names, so simply renaming the run cannot justify this step.

At `1eb1e67f`, Krishnaswami proves [F0](krishnaswami-1eb1e67f.md#what-f0-proves-about-uniformity)
without assuming that the feedback map preserves names. A finite
prefix at which the loop thread has left suffices if the remaining
pool has an infinite marked run. A run throughout which that
thread remains present is still an alternative.

**Observer histories.** Silmaril proves [when a round must receive
a name before disclosing it](../guides/ssa-offer-ni.md), including
through a second lock if the round last wrote its payload and the
formula omits the name. Reclaiming the round’s own deposit does not
count as receipt. For [marked feedback](comparisons/script-offers.md)
it suffices that the names of the parameters, projected feedback
value and its part support the resumed source loop at every
invariant entry. The test includes the remaining run. This gives
all five observations with live children under the support condition.

**Proofs at `e305ed93`.** [Krishnaswami](krishnaswami-pool-script.md) proves one-way token
separation, projected swap and a [conditional E2](comparisons/decisions-60339516.md#which-name-can-the-observer-learn).
For `SidesOne.reach` supply (F), (F⁺), W1 and the initial
invariant. Every return leaf at every reachable state must have
an initially known id. A selected thread with such an id may
return. For E2 the target has a support avoiding the secrets,
and an observer move may mention one only if the pool gives it. Transporting earlier supplies to meet
these premises and matching all marks on one run remain separate
problems.

**An equivalent one-atom test.** In
[`ObserverWorld.criterion`](comparisons/observer-world.md),
transport the observer **and the shared table** while reserving
one fresh name. A failure at some invariant entry rejects every
fresh choice there. A lock example refutes the test that keeps
the table fixed. The loop equation holds in that example.

What else would a failure on the standard heap require?

- An [infinite chain of separating tests](comparisons/contact-descent.md),
  each distinguishing one private swap at feedback with live descendants.
- [Unbounded delay](comparisons/run-uniformity.md),
  [recurring overlap of private names](comparisons/mark-uniformity.md)
  and a [drop in ordinal rank over one round](comparisons/rank-uniformity.md).
  The three witnesses may use different observers.
- [One private swap and one named observer](comparisons/run-limit.md)
  distinguishing every pair of unprojected batch lengths.
- [One fitting start](comparisons/observer-contact.md) with forced
  exposure of a private name after every sufficiently long batch.

The [historical four tests](comparisons/uniform-swap.md) have a separate
theorem. **Unrestricted uniformity is false in general.** A
[local history model](comparisons/history-uniformity.md) refutes
both five-test versions, with threadwise safety and with validity
on runs. A fresh substitute for a name can break compatibility
with the frame. The [four-test refutation](comparisons/outer-uniformity.md)
uses the same model. None settles the standard heap question.

**Effectful conversion.** See [case (a)](comparisons/run-uniformity.md#a-conversion-equivalent-to-a-map)
and [case (b)](comparisons/loop-retraction.md). In case (c), the
square and silence give [all three finite observations](comparisons/loop-cuts.md)
for arbitrary valid threaded bodies. On the standard heap,
[initial autonomous divergence agrees](comparisons/loop-divergence.md).
After interaction the converted loop matches divergence of the
original at each observer state. For a [terminating private conversion](comparisons/loop-silent-transfer.md),
Silmaril proves in [#13153](https://github.com/hiloopai/silmaril-lean/pull/13153)
that the converted loop refines the original on the standard
heap, even with multiple outcomes.
Divergence therefore agrees at **each** observer state under
the square. Only transfer of infinitely many marks from the
original remains in general.

**[Several conversion outcomes](comparisons/loop-multiple-outcomes.md).**
In [#13185](https://github.com/hiloopai/silmaril-lean/pull/13185),
Silmaril proves `SSA.LoopConversion.SilentTransfer.simulation_of_drained`
on the standard SC heap. Both bodies, the conversion and the common
exit must be valid in partial mode. The conversion must be private
and terminating, and the round square must hold in both directions.
For each admitted, named, fitting start of the original body, there
must be arbitrarily long batches in which **every reachable state
with the root’s feedback result posted has an empty live pool**.
The lengths may depend on the start. Children may survive
intermediate rounds. The converted body and common exit need
no drain condition. The conclusion is equality on all five
observations, even with different conversion results and final
heaps. `backward_of_drained` gives original-to-converted refinement
from that direction of the square alone. Joining children in
every original round suffices. A local converted round is another
sufficient condition, independent of drain.

With a unique result and final heap, it also suffices to retain
names, bound original feedback by the entry reservation, or prove
[well-founded descent on newly lost names](comparisons/loop-loss-descent.md).
In the last case children may remain live. For these single-outcome
conversions, pure-map uniformity also suffices.
Any separating observer lets the original reach live feedback
at every finite depth.

- [Confined bodies](comparisons/loop-conversion.md),
  [reversible conversions](comparisons/loop-factor.md) and
  [overwriting an unknown number](comparisons/loop-backup.md)
  satisfy all five tests.
- For a [store passing on the parameter](comparisons/loop-flush.md),
  the converted loop refines the original given that direction
  on rounds. [Finite choices of stores](comparisons/loop-alternatives.md)
  work in this direction too. The single-store converse checks
  retention of names.
- [Krishnaswami’s table-preserving child](comparisons/loop-projection.md)
  writes one to an owned zero and passes **unit**. The semantic
  round equation suffices for the loop equation, including both
  infinite observations. The new heap still carries the address.
- With a [fixed numeric store over a pointer](comparisons/loop-pointer.md),
  a two-way semantic square leaves only marked inclusion if a name
  disappears. [A local converted round](comparisons/loop-heap-coverage.md)
  discharges that inclusion on the standard heap. The original
  round and exit may still use threads.
- For a **derived** outer square, [ordinal comparison](comparisons/loop-ranks.md)
  gives the full order from original to converted under silence.
  A forward backup supplies silence and the converse. This proves
  simulation for owned stores and finite choices of them, even
  when the overwritten pointer was the last copy of a name.
  General simulation remains open even for conversions with one outcome.

### Other proof questions

[Rule checks on semantic premises](#satisfaction-of-the-revised-laws)
include uniformity. Arbitrary semantic premises can [invalidate total
read-only invariance](comparisons/total-invariant-on-runs.md).
[Generic deterministic reversal](#two-definitions-of-determinacy)
is proved for the revised predicate. Whether all models admit a
**single** deterministic base bound is a different question.

**Earlier rule tables.** Two smaller problems have different
hypotheses from the general refutations.

| Question | What is still missing |
| --- | --- |
| [Threaded S8](comparisons/partial-outer.md) | [Full λ_lab equality](comparisons/original-trees.md) gives identical annotated trees before erasure and agrees in every concurrent context. For **derivations**, partial lifting for regions and labels is equivalent. In [#13149](https://github.com/hiloopai/silmaril-lean/pull/13149), the [`PartialOuter` client](../../../tests/ssa/PartialOuter.lean) compares two standard heap schedulers differing by an unreachable entry. Deriving their outer equation requires **both** a serialization (`forkJoin` or `forkFirst`) and an exchange (`forkFork` or `forkPast`). Sufficiency remains open, even though the trees are equal. For the full table it suffices to compare [the common inputs admitting divergence](comparisons/divergent-exits.md), which may also admit returns. [One total typing](../guides/ssa-heap-total.md) or [two read-only partial typings](comparisons/read-only-exits.md) suffice at either flag, even with pure uniformity. |
| [Concurrent L1](concurrent.md#havoc-in-the-original-concurrent-table) | [One incoming cell is the exact inner limit](comparisons/havoc-depth.md) for precise exchange and absorption across allocation when returning the fresh address. The outer derivation for unbounded inputs remains open. Check changing writes and choice separately. Exchange across free fails. [Absorption across free](comparisons/havoc-derivations.md#free-absorption-is-independent) is semantically valid but underivable at either flag even in the full original concurrent heap table. The counterexample uses a precise predicate over at most three cells. |

**What an S8 countermodel must detect.**
In the original threaded heap calculus at the outer flag,
[Silmaril’s pending-join equations](comparisons/pending-joins.md)
show that any test respecting those equations and separating the
scheduler layouts must distinguish joining a child from immediately
running the parent in at least one orientation of the pair.
Whichever thread frees a cell while the other tries to inhale it,
both protocols with a join reduce to a single free under a frame.
These are finite derivations. The general partial lifting claim
remains open.

**Base M9 is refuted at the empty table.** With all five standard
contracts, [a precise reset](comparisons/standard-reset-loop.md)
has an inhabited input, a derived round equation and two typed
loop endpoints. Every output contract fails to give a loop
derivation. The nominal equation holds.

For directional S7 tests, the [constructor matrix](../guides/ssa-thread-s7.md#cder)
records the [failure of delaying a fork](comparisons/fork-past-typing.md)
even from a total nonblocking typing. Both directions of fork-fork,
reverse fork-past and total forward fork-join still need separate tests. Equations requiring two well-typed
endpoints do not supply a missing typing at the original grade.

**Refinement §4.3.** [Moving a whole-lock acquire past another thread operation](comparisons/open-lock.md)
still needs a premise on which resources the other operation uses.
The guarded swap of two acquisitions covers a special case.

[Completeness and other conjectures](release.md#questions-distinct-from-these-obligations),
atomic masking, equality for arbitrary atomic programs and total
correctness of the atomic stage are separate research questions.

## SC typing and runs

On sequentially consistent (SC) pools, the five tests are ends,
reachable observer states, autonomous divergence, infinite marked
interaction and possible joint deadlock **at the same observer state**.
Run validity checks faults, returns and stops. It allows divergence and deadlock.
I0 excludes defined base actions with no response. It permits faults
and waiting at thread operations.

| Krishnaswami’s definitions and results | Silmaril results and limits |
| --- | --- |
| [Decision 67](comparisons/refinement-e62cbca4.md), [H2–H4, N5 and N7](krishnaswami-runs.md) | H2 assumes return and stop posts monotone in known names. Run validity can hold when nodewise safety fails. See [N6 and N8](comparisons/natural-order.md) and the [exact stop-post distinction](comparisons/stop-transfer.md). Under W1, fault freedom gives validity with arbitrary returns allowed and no principal stop for [region denotations](comparisons/run-domain.md). A child writing a return into the outbox separates arbitrary trees. |
| [J0–J3, union and fork](comparisons/pool-rules-865fa836.md), [sequencing and loops](krishnaswami-guarded.md), [synchronization](comparisons/synchronization-899e2461.md) | Use [framing on runs at unchanged known names](comparisons/run-cong-frame.md) with W1 and equivariant satisfaction, and [sequencing with live children](comparisons/run-bind.md). In §4.11 even two comparisons can leave a [third thread faulting](comparisons/intermediate-fault.md) in the intermediate pool. |
| [R0–R6](comparisons/run-order-da1f1f58.md), [R7 including fork-first and fork-past](krishnaswami-stage-sound.md#when-a-fork-can-move), [inner equations and individual outer laws](krishnaswami-run-triples.md#sc-pool-equality-on-runs) | [Frame and forget names](comparisons/structural-order.md), [transfer typed observations](comparisons/typed-endpoints.md) or [exclude joint deadlock for a valid base tree under I0](comparisons/base-progress.md). Moving a fork needs total safety of the local code moved on every allowed split. Fork-first also needs `ChildStops` on the parent prefix. |
| [Ordinary and annotated specifications](krishnaswami-op-specs.md), [K3](krishnaswami-run-safety.md) and [decision 69](krishnaswami-stage-ops.md) | [Segment effects](run-invariance.md) recover the entry token. [Run order alone](comparisons/partial-locksets.md) can lose its lockset. Partial `roInv` requires the added assertion to ignore it. [Guarded SC typing](lockset-runs.md) admits both inner transfers with valid lifted contracts, action effects and input axioms giving equality at the type on valid instances. |
| [Thread laws](krishnaswami-stage-ops.md#r7-on-pool-runs) and [guarded exchange](comparisons/guarded-equations.md) | [All fourteen retained thread laws](comparisons/run-cong-thread-laws.md) hold with run-valid endpoints. Moving local code still requires its total triple. See the [historical fields](comparisons/thread-axioms.md), [handle laws](comparisons/handle-order.md) and [fork comparisons](comparisons/thread-order.md). Equal keys or a full unheld share of either lock suffice for the guarded swap. |
| [Loop simulation](comparisons/loop-retraction.md) · equations §§4.1, 4.14 and `ghost.md` | In case (b), given the typed premises and exit, the typed equation holds **iff** the substituted right endpoint types. Both tables allow active `roInv`. With substitution-closed laws the intermediate projection needs no extra proof. One zero cell refutes the shorter rule even though the terms agree on runs. The semantic map-back theorem checks names at the **new** invariant. |
| [Order on valid runs](krishnaswami-erasure.md) | [Reverse below a terminating deterministic base tree](comparisons/deterministic-pools.md), including fresh allocation. The [two-cell divergent choice](comparisons/divergent-choice.md) shows why termination matters and corrects the proposed determinism counterexample. [Outer determinacy](comparisons/run-determinacy.md) is sound for five observations under I0, including on the standard heap. |
| [Equality and erasure](comparisons/dec16-latest.md) | [P5–P6](comparisons/closed-outcomes.md) characterize blocking as joint deadlock or a reachable defined empty action. [Typed SC contexts](comparisons/scheduled-contexts.md) preserve scheduler outcomes including blocking under I0. [Different lock annotations](comparisons/lock-annotations.md) can still distinguish open pools with the same erased program. |

### Using SC congruence on runs

Stage 2 uses run validity in congruence premises. The
[§4.15 comparison](comparisons/runs-5681a2c5.md#which-congruence-applies)
gives the source history. These rules are available on public main.

- Compose a [run-valid prefix](comparisons/run-cong-bind.md) or
  [compare loop bodies](comparisons/iteration-on-runs.md#comparing-bodies).
  Use [Krishnaswami’s `LeRet.dagger_runs`](comparisons/krishnaswami-loop-runs.md)
  for a growing invariant. Silmaril’s `LeRet.dagger_of_body_runs`
  works without growth. Both are in `Silmaril.SSA.RunCong.Iter.Thms`.
  The [iteration client](../../../Silmaril/SSA/Refinement/RunOrder/Pool/Examples.lean)
  extracts both infinite observations.
- [Add a compatible frame](comparisons/frame-8126df13.md) at the same
  reservation. `SSA.SC.Pool.EquivRet.frame_runs` selects Krishnaswami’s
  proof at `8126df13`. Silmaril’s proof is in `SSA.Pool`.
  To [rename the reservation, trees and part](comparisons/run-equivariance.md)
  together, use `LeRet.perm_iff`. For an indexed stop post or the
  effect predicates, use [Krishnaswami’s permutation rules at
  `26b65f27`](comparisons/krishnaswami-perm-runs.md).
- Build Krishnaswami’s [concrete pool equality](comparisons/run-cong-interface.md)
  with `SSA.SC.EqSemRuns.pool T hE hI hW1 hL` from
  `Silmaril.SSA.RunCong.Interface.Thms`. Supply machine
  equivariance, no invention of names, support union on joins and
  locality of each base action. At `5681a2c5`, `SSA.Ref.poolDaggerInf`
  supplies the loop premise of the earlier `EqSemRuns.ofPool`
  (`19b93989`). The original judgement still uses `EqSem`.
- Apply [Krishnaswami’s typed rules](comparisons/eqsem-runs-rules.md)
  from `37b41086` (unchanged at `dd6c851b`) to any `EqSemRuns`.
  The [loop client](../../../Silmaril/SSA/Refinement/RunOrder/Pool/TypedLoop.lean)
  uses `CEqLabRuns.fix` with the pool instance to change both the exit
  and body. Silmaril’s `RunEffects.Judgment.lab_iff` then transfers
  partial typing even at a different output stoup. Run it with
  `lake build --wfail +Silmaril.SSA.Refinement.RunOrder.Pool.TypedLoop`.
- [Change the feedback state](comparisons/krishnaswami-unif-runs.md)
  using `Silmaril.SSA.KrishnaswamiUnifRuns.Thms` at `e71045f5`.
  `UnifHypR` asks for a map of invariants at **every** part.
  `LeRet.unif'_runs` compares the mapped loop to the original.
  Forward and two-way comparison also require `KeepsNames`
  on the old invariant.
- For [typed feedback labels](comparisons/krishnaswami-fix-unif-runs.md),
  import `Silmaril.SSA.KrishnaswamiFixUnifRuns.Thms`.
  `SSA.SC.CEqLabRuns.fixUnif_pool` at `952a19cc` takes the model
  assumptions above, four partial run typings, the commuting equation,
  purity and `KeepsNames`. **No caller-supplied `HasStart` is needed.**
  Invariant transport is restricted to parts with a fitting start.
  The [smaller header](comparisons/krishnaswami-fix-unif-runs.md#support-of-a-loop)
  also exports `SSA.Ref.supports_dagger_of` at `49fd2e6a`.
- [Lift a first-segment agreement or simplify a choice](comparisons/run-cong-choice.md).
  On the standard heap, `r ⊕ s = s` at the given post means both
  branches are valid there and `r ≤ s` on all five tests.
- For [Krishnaswami’s thread laws](comparisons/krishnaswami-law-runs.md),
  import `Silmaril.SSA.KrishnaswamiLawRuns.Thms`. Use `SSA.LawRuns.SC.Pool`
  for all the new proofs, including the detach helpers that take one
  unfolding of safety. Some `SSA.SC.Pool` aliases select older helpers.
  The independent laws remain in `SSA.Pool`.
- [Inline a child or move a fork](comparisons/krishnaswami-fork-scheduling.md)
  at the empty principal stop post. Krishnaswami’s `fork_join_runs`,
  `fork_first_runs` and `fork_past_runs` in `SSA.SC.Pool.EquivR` take
  validity of both trees. The latter two also need a local, total prefix.
- [Swap two forks](comparisons/krishnaswami-fork-runs.md) at **any**
  indexed principal stop post by importing
  `Silmaril.SSA.KrishnaswamiForkRuns.Thms`. Krishnaswami’s
  `SSA.SC.Pool.EquivR.fork_fork_runs` needs validity of both orders.
  The independent `SSA.Pool` theorem uses the empty stop post.
- [Compare two fillings of a program](comparisons/run-cong-holed.md) or
  [compare scheduler outcomes](comparisons/run-cong-closed.md).
  The [fork/join client](comparisons/runs-5681a2c5.md#from-a-thread-law-to-scheduler-outputs)
  uses a thread law followed by closed adequacy. Only the
  blocking-sensitive comparison needs I0.

### Which pool equality?

**The meaning of `SC.Std.poolEq` depends on the revision.**
Both meanings require valid endpoints. The order on runs compares
possible joint deadlock at each observer state as well as the four
older observations. Tree safety still occurs in `SafeRet`, `CValidReg`
and `Fill.Has`. R0–R8 prove the stage-one statements.

| Krishnaswami’s revision | Equality and laws |
| --- | --- |
| [`9daa368d`](krishnaswami-pool-contexts.md), [`3548d460`](krishnaswami-pool-laws-r.md), [`69b13850`](krishnaswami-interp-erasure.md) | In `SSA.Designated.SC.Std`, `poolEq` uses four observations and `poolEqR` uses five. The historical `CLaw` includes `acquireAcquire`. Its outer satisfaction for five observations is [false](krishnaswami-pool-laws-r.md#can-the-historical-laws-justify-a-run-equation) even when both endpoints are valid. |
| [`34bc3cf8`, notes through `aec6fb55`](krishnaswami-run-order.md) | `SSA.RunOrder.SC.Std.poolEq` is the earlier `poolEqR`. `SSA.RunOrder.Ref.CLaw` drops `acquireAcquire`. Check the new table with `SatRun`. `sat_ofPoolR` uses I0, run equality of valid axiom instances and fourteen thread goals for the nine schemas in equations §4.12. The rule tags are unchanged. |
| [`40205948` and `4173ea21`](krishnaswami-pool-orders.md) | In `SSA.PoolOrders.SC`, use `PoolEqAt` on runs and `PoolEqAtS` for four tests. The new spellings share the earlier implementations. The generic specification family is `𝒪 : OpSpecs T` in the notes. Earlier headers accept `(Sg := 𝒪)`. |

The [strict inclusions](krishnaswami-pool-laws-r.md#which-equations-survive)
compare **semantic** equations at the type, on runs and on four
observations, in that order. For **derivations**, use the
[adapters](krishnaswami-run-order.md#reusing-earlier-proofs).
`CDerOn.toHistorical` keeps the entire rule set. In reverse,
`ofHistorical` suffices when `¬ R true .law`. For a fixed equality,
inner satisfaction is unchanged. For equality on runs, historical
outer `Sat` is equivalent to `SatRun` together with `ValidSwaps`.

| Question in the switched notes | Consequence |
| --- | --- |
| N1, shared lock | [Neither inequality](comparisons/open-lock.md) holds on runs between acquiring then releasing and immediately returning. With the partner holding the lock, only immediate return can exit and only the acquire can be stuck. `n1_le` survives for four observations only. |
| T4, effect transfer | N1 no longer refutes transfer for the standard equation. [Whole-lock acquire/release](krishnaswami-pool-laws-r.md#choosing-a-theorem) still refutes transfer of every segment predicate. Unit predicates are preserved. [External generator checks also fail](comparisons/external-cuts.md) for semantic run equality in partial mode. A child waits while its parent diverges. The pool cannot jointly deadlock. |
| T2, outer soundness | Reduced law satisfaction is proved for the standard heap. [Silmaril proves `DetSound` for `EqSem.poolR`](comparisons/run-determinacy.md) with standard effects and I0. For `sigD16`, the switched table, `(specs A).lift`, `eff A` and `ax A`, [`SSA.RunOrder.SC.Std.sound_runs`](comparisons/ranked-derivations.md) proves T2 with **all** rules. `CEq.ctxEqR_runs` gives T3 in typed SC pool contexts. The proof tracks well-founded tests through derivations, including outer `fixUnif`. |
| T3, typed contexts | Krishnaswami’s [SC `outPlus`](krishnaswami-pool-contexts.md#what-can-a-typed-sc-context-observe) includes possible blocking. His non-atomic RA theorem `ctxEq_thr_raR` uses SC run order and returns ordinary RA `out`. Silmaril’s [`ClosedOverPlus`](comparisons/closed-over-plus.md) preserves and reflects deadlock-sensitive contextual tests after history erasure. For a derivation in a typed region context, use `plug` with I0, the model premises and the enabled outer uniformity condition. |

At a general model, check W1, equivariance, no invention of names,
locality, validity of lifted specifications, `ActValid` and equality
at the type on valid axiom instances. I0 suffices to lift typed
equality to runs (P7), identify refinement by choice (P8) and apply
the segment bridge (P9a). [Without I0](comparisons/typed-endpoints.md)
a branch can block at a defined empty action. The outer
[`sem_poolR` induction](krishnaswami-pool-contexts.md#starting-from-a-region-equation)
can instead take soundness of the enabled rules as premises.

### Effects of derived SC programs

[Decision 71](run-effects.md) moves `ro`, `det` and `nb` to lower sets
of the run order. [Krishnaswami’s nine §7 modules](krishnaswami-run-effects.md)
at `94785256` check the destination tag as well as the tree. Read-only
code is bounded by one return per input or by bottom. Return uniqueness
needs a fitting start. [An inhabited assertion need not admit one](comparisons/fitting-effect-starts.md).
A whole unheld lock may protect the very cell the thread owns.
A deterministic witness can reserve extra names.
Without I0, even a [single outcome and `DetR`](krishnaswami-run-effects.md#why-i0-matters)
allow a blocked branch. For deterministic base trees under I0, there is
a [comparison by one common return and final state](comparisons/common-exit.md).

**All revised standard heap derivations** satisfy
[Silmaril’s interpretation on runs](comparisons/run-effect-sound.md), in
both modes and at both equation flags. The proof uses segment soundness
for the fixed signature, specifications, effects and switched axiom
table of T2 above. It includes `roInv` and both effect transfers.
[T4(b,c)](comparisons/run-effect-judgments.md) transfer a semantic
partial type along a pool equation under W1. Total safety of the receiver
and a syntactic derivation of the transferred type are separate obligations.

To extract Krishnaswami’s effect clause for a label in either mode,
save this as `Client.lean`.

```lean
module
import Silmaril.SSA.KrishnaswamiRunEffects.Thms
import Silmaril.SSA.RunEffectSound.Thms

open SSA SSA.Designated SSA.Designated.Ref SSA.Designated.SC.Std
open scoped ProdAlg

example {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr ℕ).parts Γ l} {N : LTyR (thr ℕ).parts Γ k}
    {t : CTm (thr ℕ) Γ ξ l (.lab k)} {μ : Mode}
    (d : RunOrder.Ref.CDer (specs ℕ).lift (eff ℕ) (ax ℕ) (.lab μ L t N)) :
    SSA.SC.CEffLabR L t N :=
  (RunEffects.Reserved.Lab.author_iff.mp (RunEffects.Judgment.standard_all d)).2
```

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiRunEffects.Thms +Silmaril.SSA.RunEffectSound.Thms
lake env lean -DwarningAsError=true Client.lean
```

### Source and public imports at `34af3519`

The following comparison uses Krishnaswami’s *ssa-v2* at
`34af351999ebc09302b5b98103b3078a7c7ba77e`, in
`notes/concurrent/refinement.md` §4.15 and `invariant-safety.md` §7.10.
Import `Silmaril.SSA.KrishnaswamiEffectGen.Thms` for the
[six additional effect modules](comparisons/krishnaswami-effect-gen.md).
In `SSA.SC.CEffRegR`, `forkOf` takes any child post that supplies
the promised resource. `fork` and `forkObs` specialize it to the
partial and total rules’ posts.
[Silmaril’s `NbR.child_stop`](krishnaswami-run-effects.md#stop-after-a-child-returns)
checks the handle’s resource at each admitted return of a
nonblocking child before appending a stop.

| Source revision | Coverage and premises |
| --- | --- |
| `49fd2e6a` · equations | [Five judgement modules](comparisons/krishnaswami-judg-runs.md) in `Silmaril.SSA.KrishnaswamiJudgRuns.Thms`. `CJudg.ValidRuns` changes partial safety and retains segment effects. `EqSemRuns.ofValid` identifies any two valid trees. Its `Sat`, `DetSound` and unrestricted `Unif` proofs apply to that relation. Behavioral pool equality also compares five observations. |
| `0112d1bc` · rows 8–9 | [Released at `85c8a515`](comparisons/krishnaswami-law-runs.md). `PoolLawRuns` gives ten thread laws, three laws with **segment** read-only premises and the base-tree bridge. Silmaril also covers [the four fork laws](comparisons/run-cong-thread-laws.md), [choice and lifted base prefixes](comparisons/run-cong-choice.md), [typed holes](comparisons/run-cong-holed.md) and [closed outcomes](comparisons/run-cong-closed.md). |
| `d3fc7e26` and `85c8a515` · effects | `NbR.dagger` and `RoR.dagger` prove loop closure. The [direct `CDerOn.effR` induction](comparisons/krishnaswami-effect-gen.md#from-a-pool-promise-to-a-typing) works in both modes under the model and specification laws, `ActValid`, I0, `DetSeq` and `DetLoop`. It excludes `roInv`. Each enabled effect transfer needs refinement from receiver to donor at flag `false`. The effect clause of an equation is `True`. |
| `34af3519` · whole locks | [`NbR.acquireFull`](comparisons/krishnaswami-effect-gen.md#pool-guarantees) needs W1, ownership of the whole unlocked cell and validity of the acquire node. The algebra still assigns no tag to `acquire1`. Silmaril’s [direct typing rule](../../../Silmaril/SSA/RunEffects/EffectRules/Thms.lean) uses a partially typed continuation. The [heap example](run-effects.md#whole-and-shared-acquisition) can block at every proper share. |
| `a7a37055` · L15 | [Krishnaswami’s `SC.CEffRegR.acquire1`](krishnaswami-acquire-full.md), available at `990f4482`, derives the effect `Fx.nbOnly.both δ` from the continuation’s **effect clause** at `δ` under the held lock, its invariant, updated obligation and frame. No continuation typing is required. The generator in the calculus is unchanged. |

**Both determinacy premises are proved on the standard heap.**
Silmaril’s [`RunEffects.DetSeq.standard`](deterministic-sequencing.md)
replays one terminating path to recover a fresh name that the
intermediate value may omit.
[`RunEffects.DetLoop.standard`](deterministic-loops.md) gives one
deterministic bound for the entire loop, even if the private names
in bounds for its finite approximations vary.
[Use the two proofs together for SC and non-atomic RA](comparisons/krishnaswami-sound-runs.md#use-both-determinacy-proofs).
The worked example unfolds a loop inside a label binding and
recovers the effect by inner equality. It disables four rules at
both flags (`law`, `det`, `fixUnif` and `roInv`).

**Separate release after `34af3519`.** Krishnaswami’s
[inner-equation comparisons](comparisons/krishnaswami-eq-false-order.md)
at `6b336683` supply the receiver-to-donor order for regions
and labels at flag `false`. Silmaril’s `leRet_eqReg_inner`
and `leRet_eqLab_inner` dispense with the outer rule hypotheses.
They retain the model laws, I0, valid specifications and action effects,
and equality at the type for valid primitive axiom instances.
Krishnaswami’s [L22 at `3e0e5895`](krishnaswami-sound-order-eq.md)
uses the inner comparison in both modes. For the standard axioms,
apply `SSA.SC.Std.CDerOn.effR_eq_std` with both determinacy proofs
and exclude `roInv` at both flags. The conclusion concerns typings.

**Total read-only invariance fails with semantic premises on runs.**
[Silmaril formalizes Krishnaswami’s fork/join counterexample](comparisons/total-invariant-on-runs.md).
An actual return preserves the cell. The total join rule checks every
permitted deposit, including one with a different value. Partial
invariance holds on runs. The outer equation transfers the semantic
effect. Neither a read-only total typing nor the inner equation is
derivable in the published calculus.
[Silmaril proves the exact typing criterion](comparisons/standard-semorder.md#exactly-which-typing-steps-preserve-semantic-truth).
With names `ℕ` and permissions depending only on rule and flag,
all enabled **typing** steps preserve arbitrary semantic premises
iff `¬ R false .roInv`. Krishnaswami’s induction checks the rule
at both flags. Even outer total transfer at this one example is
incompatible with closure under the original total invariant step.

### From totality to read-only discard

**Krishnaswami proves `RoEndsTot` for every thread model and effect
algebra** in *ssa-v2* at `3a3081d7765744e3923f6407a11dfff9a05bec73`.
It discharges the [premise added when discard was corrected](comparisons/soundness-26b65f27.md#laws-and-the-discard-correction).
The argument explains why discard and total read-only invariance
have different answers.

1. `Machine.SafeDTot.not_divAt` excludes autonomous divergence
   at every reachable observer state. Internal steps decrease the
   multiset of thread ordinals, even when a fork replaces one
   thread by two. Observer moves preserve the invariant. This
   argument alone excludes neither joint deadlock nor an infinite
   sequence of marked observer moves.
2. At a fitting start, refinement of bottom entails autonomous
   divergence. For a total tree, `RoR.ends_of_tot` therefore selects
   the other read-only alternative, refinement of some return.
   `Ref.roEndsTot` supplies this bound for a region. It constrains
   possible runs. The total join rule still checks all permitted
   deposits, including those no run produces.

Import [`Silmaril.SSA.KrishnaswamiPoolRunsTot.Thms`](comparisons/krishnaswami-pool-total.md)
for both steps.
Krishnaswami’s `SSA.Machine.SafeDTot.not_divAt` uses the revised
total predicate `SafeDTotRev True`. For his return and bottom
converses and three tree laws at `af4f7fae`, import
[`Silmaril.SSA.KrishnaswamiPoolRunsRo.Thms`](comparisons/krishnaswami-pool-runs-ro.md).
Use `SSA.SC.Std.poolRoLawsTrees_std` for the tree argument of
`satOrder_std_ofTrees`. Use `SSA.SC.Std.roEndsTot_std` for the return
argument. `SSA.Ref.roEndsTot` works without assumptions on the
machine or effect algebra.

Import [`Silmaril.SSA.KrishnaswamiPoolRunsLaw.Thms`](comparisons/krishnaswami-pool-runs-law.md)
for the conditional assembly at `09a15d4c`. The superseded discard
test at `3e4adae7` excludes divergence only in the **first segment**.
Its record and conditional theorems are isolated under `SSA.V3e4adae`.
Silmaril formalizes Krishnaswami’s [counterexample and an exact
criterion](comparisons/discard-on-runs.md). Given run-valid
endpoints, omit a read-only prefix before a fixed continuation
that ignores its result **iff** the prefix refines a return or
the continuation refines bottom.

### Satisfaction of the revised laws

**Proved by Krishnaswami at the standard heap, either flag.**
The premises of each law use safety and effects on runs.
Both regions must be valid on runs. For the
[inductive effect](#two-definitions-of-determinacy), import
[`Silmaril.SSA.KrishnaswamiForkRuns.Std.SoundRunsOrderLaws.Thms`](comparisons/krishnaswami-fork-assembly.md).
The names in the table are relative to `SSA.V4b3f8f5b`.

| Revision | What it proves |
| --- | --- |
| `8692d8922d19844b1b1c580133001f0ab39d079a` | At a fitting start, validity rules out a first-step fault on the owned part. `poolInnerLawsRuns_std` supplies the heap, choice and observation equations. With read-only discard, duplicate and commute, `satOrder_std_ofFork` leaves the three fork laws. |
| `e04d168ec2635047a28e811ac3a9ae083c458cab` | `Ref.poolForkLawsRuns` supplies fork-join, fork-first and fork-past under equivariance, no invention, W1, locality and I0. First and past retain totality of the local code being moved. `SC.Std.satOrder_std_laws` gives `SatOrder` without further hypotheses. |

`SC.Std.CDerOn.soundOrder_std_laws` replaces the law argument
with this proof. Its **three remaining checks** are deterministic
choice (`DetSoundOrder`), unrestricted loop uniformity (`Unif`)
and total read-only invariance (`RoInvAtR .tot`), each only where
its rule is enabled. With those checks and two partial typings,
`SC.Std.effR_forkJoin_of_der_runs` gives an immediate fork/join
the effect of the corresponding sequence (E5). The table still
[excludes acquire-acquire](#which-pool-equality).

[Silmaril discharges `DetSoundOrder`](krishnaswami-det-order.md)
with Krishnaswami’s conditional choice theorem and the standard
converse. Use `SSA.V4b3f8f5b.SC.Std.detSoundOrder`.

[Krishnaswami’s supplement at `990f4482`](krishnaswami-sound-order-converse.md)
gives `CDerOn.soundOrder_std_laws_ofConv`
and `CEq.sound_std_order_laws_ofConv` under `SSA.V4b3f8f5b.SC.Std`. These take
the tree reversal premise `Pool.DetConv` **unconditionally** and
check `Unif` and total `roInv` only for enabled rules. Silmaril’s
`CDerOn.soundOrder_std_ofUnif_ofRoInv` and
`CEq.sound_std_order_ofUnif_ofRoInv` take only those two checks.
The source root
reaches 866 Lean modules (tree `6f3bb770daa9763c29d761b19701a7cebc10ff17`).
The 45 notes at that revision have tree
`4adfbba777e2c874d6894b3e183aeba18b76940d`.

**Silmaril proves [all eleven standard equations and observe-discard](comparisons/standard-laws-on-runs.md)**
at either flag, given both run-valid endpoints. At a fitting part,
test for a fault on the very first step. This recovers the ownership
needed for write-write and a functional, inhabited family for observe.
Elsewhere validity and both comparisons follow without such a test.
Use `ceqReg_ax_runs` and `ceqReg_observeDiscard_runs` in
`SSA.Designated.SC.Std`. For all three fork fields of the
corrected assembly, supply [`SSA.RunForkOrder.stdForkLaws`](comparisons/run-fork-order.md).
It uses Silmaril’s [independent tree laws](comparisons/run-cong-thread-laws.md).
The generic `forkLaws` takes the five model laws in the table
above and works with any effect algebra.

For the **single-witness** judgement, import
[`Silmaril.SSA.RunCong.StandardAssembly.Thms`](comparisons/standard-pool-assembly.md).
`SSA.SC.Std.satOrder_std_single b` gives the entire revised law
family at either flag. This combines Krishnaswami’s corrected
read-only proofs with Silmaril’s heap and fork laws.

### Two definitions of determinacy

| Revision of Krishnaswami's *ssa-v2* | Meaning of `DetR` |
| --- | --- |
| Lean at `3a3081d7`, §7.1 | One deterministic base tree bounds the entire program, possibly reserving extra names. The standard heap proofs of `DetSeq` and `DetLoop` above apply to this definition. |
| Manuscript at `4bbdd91b34c43309239c59e0f09b17ada8e66c20`, §7.13 (F) | The **least** predicate containing the base case and closed under refinement, sequencing and feedback of deterministic pieces. Each clause can introduce its own finite reservation. |
| Lean at `4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1`, §7.10 L24–L27 | Inductive `DetR` with constructors `thr`, `seq` and `loop`. The new `bind` and `dagger` theorems apply at every model. They require validity of the composite. |

The manuscript at `4bbdd91b` says (F) is in Lean. At that revision only
`notes/concurrent/invariant-safety.md` changed. The Lean tree
`dcdb50a97055075d73cedc83ffef0a1f7c19e9b6` is still that of
`3a3081d7`. The next commit implements (F) in `SC/Thread/EffR`.
Its Lean tree is `9ec5e0eb2bbd73f44660075b3796e4f8affebc80` (853
modules), its notes tree `4929b92de908576a5419ea4ecb0ffd63c9989cf5`
(45 notes).

**What changes at `4b3f8f5b` in the source.** In `seq`, the
continuation must have the effect at every `D′ ⊇ D₁` supporting
the reply and returned part whenever they belong to `Mid D″` for
**some** `D″ ⊇ D′`. There is no premise that `D₁` supports the
input part. `DetR.nbR` now also requires persistence of actions and
no invention of names. The SC and RA inductions drop `DetSeq` and
`DetLoop`. The SC heap theorem still checks `law`, `det`, `fixUnif`
and `roInv` where enabled.

**Which version to import.** For the [revised SC and RA inductions](krishnaswami-det-runs.md)
use `Silmaril.SSA.KrishnaswamiDetRuns.Thms`. Write
`SSA.V4b3f8f5b.Ref.CJudg.ValidOrder j` explicitly. Field notation
`j.ValidOrder` selects the single-witness version on the shared
judgement type. For the manuscript proposal (F), Silmaril
proves [leastness and equivalence to one witness](determinacy-closure.md).
`SSA.RunEffects.DetClosure.standard_iff` works at every reservation
on the standard heap, without a termination premise. `iff_single`
works at any model satisfying the earlier `DetSeq` and `DetLoop`.
The independent `seq` tests `Mid D′` at `D′` itself. Its `loop`
allows an initial return unsupported by the private reservation.
Krishnaswami’s constructors at `4b3f8f5b` use the larger-set test
above and require support of the initial return.

**The two inductive definitions agree on every machine.** Import
[`Silmaril.SSA.KrishnaswamiDetRuns.Thread.Thms`](krishnaswami-det-runs-thread.md)
for Krishnaswami’s five thread modules and Silmaril’s comparison
proofs. In `SSA.V4b3f8f5b.SC.Pool`, use `DetR.iff_closure`
for that equivalence or `DetR.standard_iff.mp` to extract a
single witness on the heap. Extending the reservation before
applying the continuation and then forgetting the extra names
avoids any growth requirement on `Mid`.

**Deterministic choice with one witness is proved on semantic
premises.** Import [`Silmaril.SSA.RunEffects.DetChoice.Thms`](deterministic-choice.md).
For a total upper branch `s` with the deterministic effect, `choice_iff`
proves that `r ⊕ s = s` exactly when `r = s`. Totality may use
a different exit contract. The proof needs no effect or totality
of `r`. `SSA.RunEffects.DetChoice.standard` discharges the
earlier `DetSoundOrder` for the heap. `pool` works under the
machine laws of [the earlier choice theorem](deterministic-choice.md).

Fourteen Lean files change in the source at `4b3f8f5b`.
Six more contain definitions or theorem types depending on `DetR`
despite identical file contents. They are `SC/Conc/{EffOrder,
EffOrderRules, EqPoolRunsLaw, EqPoolRunsTot}` and `SC/Std/{EffOrder,
EqPoolRunsTot}`. For example, `RoEndsTot` mentions `CJudg.ValidOrder`,
which uses the changed predicate through the effect clause.
The pool proof excluding divergence and the read-only tree laws
themselves have no such dependency.

**Reversal (C) is proved for the standard heap.** Import
[`Silmaril.SSA.KrishnaswamiClosedRuns.Std.DetConv.Thms`](krishnaswami-det-conv.md).
`SSA.V4b3f8f5b.SC.Pool.DetConv.standard` supplies Krishnaswami’s
exact proposition. Assume `r ≤ s`, inductive determinacy of `s`,
support of the initial part and no initial divergence of `s` beside
any environment at any larger reservation. Then `s ≤ r`.
For a single witness, `reverse_of_quiet` tests just fitting starts
beside a quiet observer. The proof chooses one exit of the base
bound and uses [reversal below that bound](comparisons/deterministic-pools.md).

**Replay from a prescribed return (§7.14).** At `eeb02c8d`
Krishnaswami [withdraws the split of a sequence](comparisons/replay-eeb02c8d.md).
A child of the prefix may need the continuation to release
a lock. The two versions have different composition laws.

| Version | Checked conclusion |
| --- | --- |
| [Original at `7b691110`](comparisons/deterministic-through-bind.md) | T4 and T5 are **false** even on the heap. The prefix has no solo empty endpoint. A sequence and a two-round loop can both finish and diverge. Replay from the empty endpoint loses the divergence. |
| [Krishnaswami at `54a6cc9d`](krishnaswami-det-thru.md) | T1–T3 and T7–T9. If interaction can empty the pool, require a solo return with the original table and token. Replay from **every** such return. Import `Silmaril.SSA.KrishnaswamiDetThru.Thms` and qualify `SSA.V54a6cc9d.SC.Pool.DetThru`. |
| [Silmaril’s two predicates](comparisons/deterministic-through.md) | `SSA.Pool.DetThru` is the **original** test. `DetThruDone` is the revised test. `clean` identifies the shape of any solo empty endpoint. T1 uses persistence of the actions in the tree. |
| [Revised composition](comparisons/deterministic-done-bind.md) | `DetThruDone.seq` and `.dagger` prove T4 and T5 for the induction on `DetR`. They use validity, W1, equivariance, persistence and no invention. Use `.loop` instead of `.dagger` to omit support of the body function and entry. Supply validity of the loop and check **all** invariant entries. None of these rules needs I0. |

**T6 and generic reversal are proved.** Import
[`Silmaril.SSA.DeterministicThrough.Inductive.Thms`](comparisons/deterministic-through.md#inductive-determinacy-t6-and-the-converse-c).
Silmaril’s `SSA.Pool.DetThruDone.of_detR` uses W1, equivariance
of the machine and formulas, no invention, persistence of actions
and I0. `reverse_of_inductive` tests upper nondivergence only
at fitting quiet starts. The order supplies code support. The
initial part need not be supported at the minimum reservation.
`detConv_of_progress` gives the exact source proposition.
[`DetThru.iff_done`](../../../Silmaril/SSA/DeterministicThrough/Compatibility/Thms.lean)
identifies Krishnaswami’s revised test with `DetThruDone`.
A deterministic single witness is unnecessary.

**[Krishnaswami’s proofs at `b0560279`](krishnaswami-det-thru-all.md).**
Import `Silmaril.SSA.KrishnaswamiDetThruAll.Thms` and use
`SSA.Vb0560279.SC.Pool` and `SSA.Vb0560279.SC.Std`.
Compare the hypotheses with the independent proofs above.

| Source module | Conclusion and comparison |
| --- | --- |
| `Thread/DetThruSeq` | T4, `DetThru.bind`. The continuation is supported and must pass if the intermediate post holds at **some larger or equal** reservation. Silmaril’s `.seq` needs no global continuation support and checks the post at the current reservation. |
| `Thread/DetThruLoop` | T5, `DetThru.dagger`. Assumes a growing invariant, support of the body and entry, and loop validity. For replay it checks parts supported at their reservation. Silmaril’s `.dagger` drops growth and loop validity but checks replay at **all** admitted parts of each supported entry. |
| `Thread/DetThruAll` | T6, `DetR.thru`, then `Pool.detConv`. Krishnaswami uses locality of all actions, which implies persistence. `Machine.Sched.not_detR` excludes scheduler choice at parts with a fitting start. |
| `Std/DetConv` | `detConv_std`, `detSoundOrder` and `flip_not_detR` on the standard heap. `CDerOn.soundOrder_std_det` and `CEq.sound_std_order_det` retain the two checks for enabled `fixUnif` and `roInv`. |

This source revision adds the four modules above, updates
`Thread/DetThruOrder`, `Thread/DetThruThr`, the SC root, the
layout and five notes. Its Lean and notes trees are
`bd9f3cf1c906a8c3ef95a4deb3295ca469c4796f` and
`18b2c8d615b69411988da4511c662794c4e6f8d6`.

### Getting the joint conclusion from a standard derivation

Krishnaswami’s [`CDerOn.soundOrder_std` at `91606423`](comparisons/krishnaswami-sound-runs.md)
takes [six model or rule hypotheses](comparisons/soundness-26b65f27.md#the-standard-heap).
`RunEffects.DetChoice.soundOrder` discharges the three about
determinacy. Supply `fun b _ => satOrder_std_single b` for the laws.
Two semantic rule checks remain where enabled, uniformity and
total read-only invariance.
For **any** standard heap derivation `d`, use [`SSA.RunEffects.Judgment.standard_semOrder d`](comparisons/standard-semorder.md).
It gives the exact `SemOrder` conclusion even with both effect
transfers, `roInv` and `fixUnif` enabled. The
[earlier three-import example](https://github.com/hiloopai/silmaril-lean/blob/de2c19a1d0a52bd9332b7b5a06817657d6cec722/docs/ssa/ssa-v2/current.md#getting-the-joint-conclusion-from-a-standard-derivation)
shows the proof by cases on the judgement. It uses segment
soundness for the published rules.

For the **inductive** effect, apply
[`SSA.V4b3f8f5b.Ref.CJudg.SemOrder.of_single`](krishnaswami-det-runs.md#migrate-a-judgment)
to `standard_semOrder d`. This proves the joint conclusion with
the same equality at both flags. The two judgements agree on
the heap. The forward implication works on every model, keeping
the same interpretation of safety and equality.

**Rows 6–7 of §4.15.** For [Krishnaswami’s `HoledRuns.equivR` and
`EquivRet.outPlus_closed_runs`](comparisons/krishnaswami-closed-contexts.md),
import `Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR.Thms`.
For the [standard application at `990f4482`](comparisons/krishnaswami-closed-order.md),
import `Silmaril.SSA.KrishnaswamiClosedRuns.Std.EqPoolHolesRuns.Thms`.
`SSA.V4b3f8f5b.SC.Std.CEq.ctxEqR_std_order_laws` takes the
enabled-rule checks for `det`, `fixUnif` and `roInv` and gives
`Fill.CtxEqRuns` for regions at either flag.
It uses run validity of the hole programs and fillings. The
earlier `Fill.CtxEqR` still asks for threadwise typings.

At `159258dd064e7c4fbffc2023d795a84327b6c3e7`, Krishnaswami
[derives the heap equation](krishnaswami-shared-runs.md) using
`NoDetRo`. His revised `prog3_ctxEqR_order_laws` therefore needs
**no** invariant premise. In the public `990f4482` version of
that example, the premise is still part of the type. Import
[`Silmaril.SSA.KrishnaswamiSharedContexts.Thms`](comparisons/krishnaswami-shared-contexts.md)
for `SSA.V014e1d3a.SC.Std.prog3_ctxEqR_order_laws` with no
premise. For any derived region equation at either flag,
`SSA.StandardClosedRuns.CEq.ctxEqR_std_order_laws d` drops
all three guards.
The `159258dd` revision changes nine Lean
files, the layout and two notes. The Lean and notes trees are
`7e7fdff2c9cec6778f7f50832ed850c787a7c332` and
`800e0b7756eaa9c9a2e9ce3e0e534a41af1948a4`.

Silmaril’s [independent standard result](comparisons/standard-closed-runs.md)
works directly from a derivation. Use `StandardClosedRuns.observe`
with `region d` or `label d`. For the heap example,
`prog3_outPlus` gives the unique exit, seven in the original
whole heap, including when that heap is nonempty.

For Krishnaswami’s [scheduler simulation and adequacy](comparisons/krishnaswami-closed-runs.md)
(K5 and P5), import
`Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacy.Thms`.
In his `RelRuns`, both posts are unrestricted. Silmaril’s
[independent relation](comparisons/run-cong-closed.md) takes
an indexed return post and excludes a principal stop.
Its closed outcome theorem needs neither W1 nor separate support
bounds on the heap and frame.

The two definitions of `HoledRuns` put different conditions on
postconditions indexed by known names. Growth means an admitted
result or part stays admitted as more names become known.

| Constructor | Krishnaswami at `7b667207` | [Silmaril’s independent definition](../../../Silmaril/SSA/RunCong/Holed/Defs.lean) |
| --- | --- | --- |
| Sequencing | No growth premise | The intermediate return and final stop posts grow. |
| Loop | Both the invariant and exit post grow. | Only the invariant must grow. |

**[Shared proofs](krishnaswami-shared-runs.md#shared-proofs-and-the-deadlock-premise)
at `014e1d3abdbd796da37553646f2c993516745ff8`.** Krishnaswami shares the
stage 1 and run proofs of deadlock, fork movement and observation.
In the source, use `RelRuns.settle`, `.run_reaches` and
`.not_enabled` for the deadlock argument. `Cfg.setThr_comm`
now has one definition in `PoolClosed`. The two substitution
proofs remain separate because `Fill.Has.hasRuns` asks for
growing posts. Likewise `GoodQ.step` tracks the token table
needed by its stop post. The earlier public releases keep their
names and premises. This source revision changes eleven SC files,
the layout and two notes. Its Lean and notes trees are
`2c048fe3e3a7dbfa46f48177d21b4e43cc41d1a8` and
`a5ac8e25c583d8a5f6cdf03cbd1cb7cc0982e981`.

**When do the two classes give the same tests?**
[Silmaril translates the closing programs](comparisons/ra-run-contexts.md#when-the-grammars-agree).
On non-atomic RA, order in Krishnaswami’s tests implies order
in the independent tests.
With W1 and growing hole posts the converse holds too, including
for region and label holes. No growth of intermediate posts need
be assumed. The translation can shrink them.

**One label derivation, both classes of closing tests.** Each call
may supply a different argument. The first conjunct uses
[Silmaril’s context theorem](comparisons/run-contexts.md).
The second uses the [standard label theorem](comparisons/standard-closed-runs.md)
for Krishnaswami’s tests.
This avoids any inclusion assumption between the grammars.

At either flag and for any selection of rules, the closing tests
give equal scheduler outcomes including possible deadlock. Both
fillings are valid on runs, so the programs are fault-free from
token-free starts with a compatible frame. For a region equation
in Silmaril’s tests, use `ctxEq_std_order d`. Recovering the
earlier contextual relation also requires threadwise typings of
the fillings. None of these implications gives the converse
needed to derive the base §1.9 equations from semantic agreement.

Save as `LabelRuns.lean`.

```lean
module
public import Silmaril.SSA.StandardClosedRuns.Thms

open SSA SSA.Designated SSA.Designated.Ref SSA.Designated.SC.Std
open SSA.RunEffects.Judgment
open scoped ProdAlg

public theorem labelTests {A : Type} [DecidableEq A] [Infinite A]
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr A).parts Γ l} {N : LTyR (thr A).parts Γ k}
    {t u : CTm (thr A) Γ ξ l (.lab k)} {b : Bool} {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (.eqLab b L t u N)) :
    RunContexts.CtxEq (model A).Mt (thr A).sem (Label.ty L N) ∅ (Label.fill t) (Label.fill u) ∧
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model A).Mt (thr A).sem (Label.ty L N) ∅
      (Label.fill t) (Label.fill u) :=
  ⟨Label.semOrder_context SSA.Std.equivariantD16 SSA.Std.noInventD16
    Heap.w1 SSA.Std.localActD16 not_blocked (standard_semOrder d),
    StandardClosedRuns.label d⟩

#print axioms labelTests
```

```sh
lake build --wfail +Silmaril.SSA.StandardClosedRuns.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true LabelRuns.lean
```

For rules with **semantic** premises, use Silmaril’s
[checks on individual applications](comparisons/run-effect-rules.md).
These permit outer effect transfer, whole-lock acquisition from the
continuation’s effect clause alone, and total invariance with a
first-segment test. The extended rules can occur inside proofs.

### Total triples on runs

See [§10 at `60339516`](comparisons/decisions-60339516.md#when-can-a-total-witness-depend-on-the-input)
for the pointwise lower closure T↓ and the hereditary closure T⇓.
See [the later P6 and P7 proofs](#which-source-files-changed) for the
status of the induction and the closed hereditary triple.
The earlier X, O and P labels below belong to §§1–9.

In `notes/concurrent/total-runs.md` at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`, Krishnaswami asks
whether total correctness can pass down the pool order, compose
through fork and a loop with a decreasing variant, and exclude
deadlock in a closed program. X1–X4, O1–O2 and P1–P5 below use
**that note’s numbering**. Its §7 list of design questions persisted
at `ccc6d3b1`, even after the [RA-R1 proofs](#ra-validity-and-open-observers).

| Candidate | What the examples test |
| --- | --- |
| T0 · Validity and no autonomous divergence at any reachable observer state | In X1 each lock user stops or waits if its partner stops moving. Together the two can alternate forever. X2 has a [closed two-lock deadlock](../guides/ssa-deadlock-outcomes.md) with bounded work. The scheduler example gives no typings for X2. |
| T-fin · Validity, no bottom and finitely many internal steps on each run | X3 proposes comparing repeated reads of an increasing counter with a single read. The five observations still need proofs. Even T-fin allows an observer to move forever while a thread waits. |
| T-lv · T-fin with the lock levels respected | [Krishnaswami’s X4 theorem](comparisons/krishnaswami-pool-levels.md) compares immediate return with acquiring two whole free locks and releasing them in reverse order. Both protect only the empty part. If their levels fail to decrease, equality holds yet every threadwise total post fails on the four operations. Silmaril’s `standardX4` exhibits a completed heap run. The theorem omits creation and destruction. |
| T↓ · Refinement of a tree with the existing total triple | At fixed environment and argument, a pointwise tree can depend on the holding, including the obligation token. A uniform tree must work on every admitted holding. The proposal allows semantic trees with no syntax witness. |

**[O1 fails for uniform witnesses. O2 can fail even pointwise.](comparisons/uniform-total.md)**
Import `Silmaril.SSA.UniformTotal.Thms` from
[#13136](https://github.com/hiloopai/silmaril-lean/pull/13136).
In `SSA.Pool.TotalBounds`, `Uniform` chooses the tree before the
holding, `Pointwise` chooses it after the holding, and both require
`Bounds` at every supporting reservation. `Lab` uses the uniform
test at each environment and label argument. In both examples a
held level is absent from the entry lockset. The input fits an
observer but violates `HeldInv`.

- **O1, uniform iteration.** At `95e9c8ce` Krishnaswami sketches
  a recursive witness `W n x` if the next variant is determined
  by `n` and the value going round. This gives a candidate at
  each **fixed** initial variant. The conclusion hides that
  variant. In `Example.no_common` the body exits immediately.
  Each slice has a witness. After hiding, one tree would have
  to meet conflicting exit-lockset tests on the same physical
  part. `Example.fixed_ceiling` tests both at ceiling 1 and the
  empty lockset. `Example.loop_pointwise` still supplies a tree
  per holding. The failed inference is uniform `fixTotal` at
  the initial union.
- **O2, read-only invariance.** `Example.no_bound` excludes
  every witness for the strengthened return at one input,
  giving `Example.not_pointwise`. With fitting starts, W1 and
  lockset-insensitive exits, `pointwise_roInv` supplies a
  return witness. On the standard heap `track` preserves the
  extra recorded levels. `pointwise_roInv_held` allows arbitrary
  exits when each token admits a compatible lockset or is absent.
  See the [partial rule](comparisons/partial-locksets.md) and
  [the later T↓ proof](comparisons/total-closure-bounds.md), which
  allows the witness to use a larger reservation.

**[A sufficient condition for uniform iteration](comparisons/total-variant-loop.md)**
is `VariantLoop.Cover`. At each argument, cover the initial
union by one variant slice. At each possible feedback value,
cover the union over strictly smaller variants by one smaller
slice when that union is inhabited. The covering indices use
only names from the environment. `fix_std` constructs a
supported upper tree by well-founded recursion on these
indices. The body witnesses can depend on the ghost.

**[Amalgamation (A∪) fails even for compatible holdings (O1(c))](comparisons/coherent-union.md).**
In [#13150](https://github.com/hiloopai/silmaril-lean/pull/13150),
Silmaril proves Krishnaswami’s proposed lock counterexample.
Take and release a level-zero lock protecting the empty part.
On the unheld whole at ceiling 0, returning immediately is a
total upper bound. On the unheld half at ceiling 1, the program
itself works. No single tree works on both, even with an
arbitrary exit post. Both inputs fit and satisfy `HeldInv`.
The comparison on the half forces possible blocking before
return, incompatible with totality on the whole at ceiling 0.

At ceiling 1 the program works on both with the adjusted exit.
Two further independent heap proofs rule out common witnesses.

- [At equal ceilings](comparisons/equal-ceiling-union.md) two
  exact held locksets suffice, even at an unbounded ceiling.
- [With the same token and empty lockset](comparisons/same-token-union.md),
  vary only the number protected by the whole lock. Each input
  has a return witness. At ceiling zero no tree works on both.
  For this pair a positive ceiling suffices. Uniform iteration
  fails even with compatible holdings.

**Scope of the later manuscript claim.** At `aa55df56`, §10.2(e)
calls O1 false for T↓. Its one-round argument excludes a **uniform**
tree. Each input still has an upper tree, so this argument leaves
general pointwise iteration unresolved. Conversely, knowing the
next variant in §4(a) does not select a common initial witness.
Krishnaswami proves [iteration for hereditary T⇓](krishnaswami-total-closures.md#sequencing-and-loops-o1)
without that selection. These are semantic tests. The negatives
give no underivability result for the original typing rules.

**Krishnaswami [proves P1 and P2](krishnaswami-total-runs.md)** at
`2a6dc9b0`. For a closed equation and a total typing of its
right side, `run_tripleTotal_below_std` gives the scheduler
triple of the left side, subject to the two semantic rule guards.
Silmaril's `TotalRuns.standard_below` removes both guards for
derivations and permits different rule sets. The author's
`Sys.StepsInf` counts reachable bottom as well as infinitely
many steps. `TotalRuns.finiteSteps_iff` identifies its negation
with Silmaril’s finite work condition.

In the [independent P1–P2 proofs](comparisons/total-runs.md),
`TotalRuns.closed_at`
transfers the scheduler’s total triple from a `SafeAtT` witness
that may vary with the owned world. It includes every compatible
frame and uses I0 to exclude blocking. `finiteSteps` proves
that an existing threadwise total proof excludes reachable bottom
and infinitely many internal steps on a run. An observer can
still postpone a return forever. This says nothing about T-fin
passing down the five-clause order.

**[Silmaril proves P3 and implements P4](comparisons/total-run-rules.md).**
For P3, absence of initial autonomous divergence beside a stationary
observer suffices for choice cancellation, discard and the two
fork movement laws under the stated typing and effect premises.
Fork movement uses locality of the moved code, which gives the
total certificate required by the scheduling laws. The equation
constructors themselves are unchanged. For P4, `TotalRunRules.DerOn`
checks the conclusion's mode at each `roInv` step. Both modes have
flag `false`, so a permission on the flag alone cannot make this
distinction. The restricted calculus admits partial invariance
on arbitrary true premises under the other enabled-rule hypotheses.

### RA validity and open observers

**P5, RA-R1 (§5.2).** In `total-runs.md` at `d074be4b`,
Krishnaswami proposes reading partial safety on SC runs after
erasing histories. For [Silmaril’s independent proof in #13121](comparisons/ra-erased-runs.md),
import `Silmaril.SSA.RAErasedRuns.Thms`. Its `standard` theorem
covers every derivation in the earlier `RunOrder.Ref.CDerOn`
table with standard specifications, algebra and axioms.
Partial safety and effects pass to programs below the original
on SC runs. A read-only region can retain a lockset-free
invariant. Total safety remains threadwise.

[Native safety in #13112](comparisons/ra-inductive-order.md)
uses inductive effects at `4b3f8f5b`. On arbitrary true semantic
premises G1 refutes native invariant strengthening in both modes.
Under RA-R1 the strengthened G1 post holds in partial mode.
[Contextual adequacy in #13120](comparisons/ra-run-contexts.md)
preserves and reflects SC order and equality in the run-typed
closing tests of `990f4482` after history erasure.

At `63e9a0d7` [Krishnaswami proves soundness](krishnaswami-ra-erased-runs.md)
for `SSA.Ref.raRuns`. At `d92c7ea6` he proposes three native end
theorems. The [clients](../../../tests/ssa/krishnaswami/RAEndTargets.lean)
in [#13147](https://github.com/hiloopai/silmaril-lean/pull/13147)
obtain all three using Silmaril’s earlier proofs. Start the main
thread with empty handles at a current owned view. `closed`
rules out faults and identifies erased exits, possible divergence
and possible deadlock with SC. `triple_of_semInOrder` gives a
framed native triple from the author’s partial region judgement.
Partial validity alone permits divergence and deadlock.

At `ccc6d3b1` [Krishnaswami proves the closed theorems](krishnaswami-ra-end-runs.md)
using `RInvRuns`, released in
[#13155](https://github.com/hiloopai/silmaril-lean/pull/13155).
An immediate fault test supplies the step
splits. `PoolFollows` preserves validity up to the main return.
`validRuns_exits_sub` retains the frame on the original exit.
`validRuns_exits_main` checks the post and current view on a
fresh representative. His standard theorems at this pin retain
the two checks for enabled `fixUnif` and total `roInv`.
`run_tripleTotal_runs_std_det` uses the unchanged **total**
interpretation and requires the full observation back.
With the partial-only invariant rule at `ddf4dcc1`, the author’s
standard soundness theorem on runs needs only the enabled
`fixUnif` check. See [the later rule revisions](#which-source-files-changed).

**Native total correctness (§10.8).** Krishnaswami proves
the [native end theorem from hereditary validity](krishnaswami-1eb1e67f.md#closed-programs)
at `933cfb5a` using the guarded relation. The question left at
`aa55df56` has an [independent proof in Silmaril](comparisons/native-ra-total.md)
in [#13211](https://github.com/hiloopai/silmaril-lean/pull/13211).
Use `SSA.NativeRATotal.closed_below` for T↓ or `.closed_cl`
for T⇓. Validity in the RA interpretation is equivalent to
SC validity on erasure. The conclusion concerns schedules on
the **non-atomic RA machine itself**.

Require nonempty outcomes for every defined base action (I0).
At every admitted heap the main thread must be able to start
alone with empty thread resources, top ceiling and no held
levels. Each allowed return gives back the full obligation.
The initial RA view must be current on the owned part. The
frame may be stale. Under these conditions `RPoolTripleTotalV`
excludes faults, divergence and deadlocks, and preserves the
frame on return. `exists_exit` gives an actual returning
schedule. The [G1 client](../../../tests/ssa/native-ra-total/Client.lean)
uses a strengthened post where threadwise total validity fails.
The theorem concerns closed non-atomic runs. RA-R2 below treats
the open observations.

**[RA-R2 for non-atomic observers of erased resources](comparisons/ra-open-runs.md).**
In [#13143](https://github.com/hiloopai/silmaril-lean/pull/13143)
Silmaril’s `RAOpenRuns.leR_iff` identifies the open order with
SC `Pool.LeR` on the RA-R1 validity domain. Pool instructions
operate on native histories. Locks, children and outboxes transfer
views. All five observations forget clocks. Reflection permits
abstract exchanges of the observer’s owned memory.
In [#13148](https://github.com/hiloopai/silmaril-lean/pull/13148),
[`outbox_post`](comparisons/ra-open-runs.md#what-does-a-return-guarantee)
checks every pending return of a valid singleton at the **reached**
name set. The saved worker view extends its input view and is
current on the returned part. Restricting
to executable observers, observing clocks and adding atomic CAS
are separate questions. The non-atomic open order is Silmaril’s
choice of observer for the proposal in §5.2 at `d074be4b`.

### Changing signatures

- [Strict annotated X1](signature-restriction.md) transfers every selected
  rule from the **restricted** logic. Match the designations, reindex
  the observation policy and supply a source ghost sort for each mapped
  action. For [independent logics](signature-transport.md) a bound on
  generators alone [fails for a read](comparisons/action-grade-bound.md)
  with only `op` and `bot`. With `stoup` and `app` alone,
  [exact effect summaries](signature-transport.md#when-is-reflection-necessary)
  are necessary given forward predicate preservation.
- [X0, X2 and X4](comparisons/signature-restriction.md) compare a fixed
  SC target with its reduct. Contracts must pull back. Closed outcomes
  and blocking agree up to renaming. A particular step lifts with the
  same fresh names only if they avoid the source support. X3 instantiates
  a model theorem with its own premises. For T1 with both inner effect
  transfers, [`valid_of_innerSat`](comparisons/signature-restriction.md#inner-equations-and-soundness)
  checks translated user axioms at the type when the inner law rule is
  enabled and both sides are valid. [X5](comparisons/designations-311db28d.md)
  transports erased equations with matched designations and axiom images.

For the [historical table](comparisons/signature-restriction.md#using-the-strict-x1-restriction),
`runs := true` selects five observations and **retains** the exchange of
acquisitions. For the [revised table](comparisons/run-restriction.md),
use `transportRun` and `Revised.strict_sem`. Check enabled laws,
determinacy and uniformity in the target. With target satisfaction,
axiom inclusion and a grade map reflecting promised predicates,
`outerSat_of_grades` needs no I0.

[Supported hole families](comparisons/run-restriction.md#open-programs-with-several-holes)
preserve and reflect open run order. For [one RA pool and its image](comparisons/ra-restriction.md#observing-deadlock),
equivariance and bijective replies preserve deadlock-sensitive outputs
even under contractions. Comparing **different** valid regions in
arbitrary target contexts via `ra_contexts_eq_plus` uses a target
overlay and I0 on all target actions.

## Release–acquire and CAS

[B6a](krishnaswami-interp-erasure.md) erases a tree over an interpretation.
In [B6c at `689b6d0e`](krishnaswami-atomic-erasure.md), Krishnaswami
proves `CTm.outR_er_mach` for a fault-free annotated atomic program
and `CDerOn.run_triple_er_mach` from a stage typing. `ETm.den₀`
uses only physical actions. This removes ghost instructions. Projecting
a final history to its last values is a separate operation.
Decision 70 drops B6b and retains `Ref.Model` and `Ref.Interpretation`.

At [`b386361f`](krishnaswami-relabel-sound.md) Krishnaswami proves
the **standard non-atomic** erased framed triples on `RAV.mach` in
both modes. Totality uses the observation post and excludes divergence
and deadlock. Typings need valid action effects and exclude both inner
effect casts. For already erased code, `ETm.outR_den₀` requires only
equality of the restricted machines. This compares one code tree
on two machines. It supplies no arbitrary atomic equation.

| Starting point | Result |
| --- | --- |
| Closed, non-atomic SC program valid on runs | [Transfer to RA](comparisons/closed-over.md) at a current owned view and an empty principal stop post. Erased outcomes and possible deadlock agree. The [withdrawn race example](comparisons/resource-bounds-5f29657e.md) already fails the SC premise. |
| Any derived standard heap judgement, either flag | [`SSA.RAStandardOrder.standard` and `rsafe`](comparisons/ra-standard-order.md) give joint soundness and native safety, including both endpoints of equations. `regionEq` and `labelEq` give deadlock-sensitive equality after erasure in Silmaril’s run-typed non-atomic RA tests. The universal native `roInv` premise fails in **both** modes on the heap with natural-number names. |
| [Partial RA validity on runs (RA-R1)](comparisons/ra-erased-runs.md) | `RAErasedRuns.standard` takes any standard derivation. For semantic typing steps only **total** invariance needs a restoration test. Native partial safety implies the new relation. The fork/join G1 refutes the converse. |
| [RA in Krishnaswami’s run-typed tests](comparisons/ra-run-contexts.md) | `RARunContexts.ctxLe_iff` and `ctxEq_iff` preserve and reflect SC contextual order and equality after erasure. No growth of hole posts or I0 needed. `regionEq` and `labelEq` take every standard equation at either flag. Test non-atomic RA at a current owned view. |
| Native RA with inductive determinacy | [`SSA.RAInductiveOrder.standard`](comparisons/ra-inductive-order.md) covers every standard derivation. For **arbitrary true native premises** on natural-number names, `typing_steps_iff` requires disabling `roInv` at flag `false`. First-segment restoration suffices at individual uses. |
| Step-one pool to native RA world, CAS §4.5 | [`CASWorldBridge.typed_closed`](comparisons/cas-world-bridge.md) gives both invariants at the same known names at every reachable state of a closed, resource-valid standard program from a valid framed start. For arbitrary snapshots, `world_iff` checks support of views, memory and tokens and a fallback formula for detached children. Enlarging the known names alone can fail. |
| Program mixing ordinary and atomic operations | [Strong SC ⊆ RA ⊆ SC♭](comparisons/mixed-sc-bounds.md) for successful behaviors. Exclude reachable RA faults for the lower bound. Use consecutive histories for the upper. With both premises, agreement of each readable CAS mismatch with the latest value suffices for exact strong-SC outcomes and deadlock. Both inclusions can be strict. |
| Mixed program typed with the whole share at each CAS | [Silmaril’s stronger CAS contract](comparisons/mixed-whole-cas.md) gives equality with strong SC after projection, including divergence and deadlock, from a current owned view and a valid heap input free of protocol and thread resources. The frame may be stale. Other operations can use fractions. The atomic typing exclusions below still apply. |
| An atomic operation | Krishnaswami’s [nine clauses](krishnaswami-stage-clauses.md) include allocation, compare-and-swap (CAS), exchange and unshare. [Caller rules and Sail replies](comparisons/cas-stage.md) distinguish ownership transfer on success from a pure mismatch fact. [Discarding a CAS](comparisons/cas-discard.md) can change the next reply. |
| A region or label typed at the atomic stage | [Stage validity](krishnaswami-stage-sound.md) at either mode excludes `roInv`, `eqEffectReg` and `eqEffectLab` at flag `false`. [Generic safety](lockset-runs.md) needs only the first exclusion. Silmaril’s [physical RA and strong SC triples](comparisons/atomic-stage-adequacy.md) cover each region or label input from a heap precondition with empty cells and thread resources. RA requires a current owned part. The frame may be stale. Neither mode guarantees termination. |
| A closed typed atomic region | Krishnaswami’s [framed run triples](krishnaswami-run-triples.md#a-closed-program-on-the-atomic-machine) use an arrow exit and a heap precondition with empty protocol cells, empty thread resources and the initial obligation. Start with a current owned part and any compatible frame. No reachable fault. Every nominal exit has a fresh representative preserving the frame. Currency is guaranteed on the returned main part. The three typing exclusions above still apply. |
| Single CAS, §8.2 items 11–12 | Krishnaswami’s [`casOnce_returns`](krishnaswami-pool-contexts.md#what-can-the-cas-program-return) and [`casOnce_er_returns`](krishnaswami-atomic-erasure.md) exclude faults from **any** memory and view. On exit, success or mismatch 1. Silmaril’s `casOnce_outR_eq_erased` equates the ordinary scheduler outputs. The triple uses `aEff` and empty axioms. It does not force an exit. |
| Ignoring a mismatching CAS, §5.4 | [Silmaril’s `discard_refines`](comparisons/cas-view-refinement.md) permits any safe direct continuation. Require visibility of the first timestamp and exclude every successful comparison. Prefixed outcomes after erasure and possible deadlocks are included in the direct ones. The reverse can fail. Even a same-value success changes the raw history. |
| Ignoring `cas(l, w, w)` | [`discard_clocked`](comparisons/cas-timestamp-collapse.md) transfers erased outcomes and possible deadlock to the safe direct continuation, even on success. Start alone with consecutive, clock-bounded histories and visibility of the first timestamp at `l`. The continuation can fork. With an existing peer, fault masking can defeat this comparison. |
| Krishnaswami’s two sequential increments, §7.3 | [Silmaril proves termination and exact exits](../../../Silmaril/SSA/CASCounterTermination/README.md) on RA and strong SC for the closed `counterUse`. Four RA steps return 1 and leave 2 at the fresh cell. SC♭ and a heap with spurious CAS failure also admit divergence. There are no other writers. |
| Finite pool of `N` concurrent increments, §7.3 | On RA and strong SC, [all workers finish](comparisons/cas-many.md) with distinct returns 0 through `N−1` and final counter `N`. Any winner order can attain the sharp `N(N−1)/2` mismatch bound. All start expecting zero at one initialized cell. RA starts with one message at a positive timestamp seen there by each worker. [Two workers](../../../Silmaril/SSA/CASCounterPair/README.md) retry exactly once between them. |
| Two competing CAS operations, §6 | On the [closed erased RA pool](comparisons/cas-winners.md#the-two-forks-in-6) with a fresh zero, exactly one child writes, either can win and unshare returns 1 or 2. The pool finishes in nine steps without a fairness premise. On an existing history both comparisons can miss. |
| Resource typing of CAS choice | [`CASChoiceTyping`](comparisons/cas-choice-typing.md) splits the token, types both children, joins and cleans up. Both programs preserve the frame at `Fx.none` in partial mode without an axiom or effect transfer. The numeric pair uses the original signature. The Boolean pair adds `isOne`. |
| Two-CAS choice versus `flip` | [Typed placements including nested children](comparisons/cas-child.md) agree on projected returns, possible divergence and joint deadlock. Both are fault free. Use `number_context` or `flipCas_context` at the common closed hole judgment, a partial context with the three stage exclusions and a current owned part at the initial obligation. The [main-thread comparison](comparisons/cas-continuation.md) works at any start. A [typed observer](comparisons/cas-choice-typing.md#what-a-typed-observer-sees) distinguishes full histories. |
| Binary lock, §7.1 | [Forced unlock across transfers](comparisons/guard-transfer.md) on initialized, ownership-compatible runs. Assume a monotone lock protocol with an exclusive guard. Any positive share together with the guard suffices. The owner’s timestamp is strictly past every free entry. An issued `cas(1,0)` is enabled and every reply is success. Applies also to the ghost stage. The [local triple](comparisons/cas-winners.md#cas-unlock-in-71) must still allow a miss in an arbitrary snapshot. |
| Ghost observations or independent designations | [Decision 68](comparisons/interpreted-actions-2920f0f3.md) requires observable predicates at the atomic stage to survive dropping protocol cells. See Silmaril’s [guarded](comparisons/mixed-derivations.md) and [designated](comparisons/mixed-designations.md) proofs, including the additional `ReadOrbit` premise with `roInv`. |

Earlier clients remain available for [marked terms](comparisons/revisions-dec16.md),
[atomic triples](comparisons/protocols-1e57f9a6.md),
[message passing](comparisons/refinement-a2ebf544.md),
[interpretations](krishnaswami-syntax.md), [guarded observation](../../../tests/ssa/krishnaswami/GuardedObserve.lean),
[indexed signatures](krishnaswami-designations.md) and
[direct typing before decision 69](specified-runs.md).

### What a whole atomic token proves

**Prior visibility (RA-V) holds on initialized runs.** Silmaril’s
[proof of CAS §6](comparisons/atomic-visibility.md) starts in a fitting
cell-free world with monotone posts. Every reachable physical pool has
a compatible world up to renaming. Along any chain of the allowed
ownership transfers, a thread with the whole token already sees
every timestamp and publication in that location’s live history.
For pre-existing cells supply the initial `Covered` invariant.

Silmaril’s [snapshot test](../../../Silmaril/SSA/WholeToken/Thms.lean)
uses the empty protocol. Currency of the owner, a whole token, a split
and `AtInv` together require exactly a chain and visibility of its first
timestamp. With messages 0 then 1, a CAS expecting 1 can still report 0.
The example makes no claim that this owner is reachable from allocation.

For a finite join, `visible_iff` reduces visibility at a whole owner to
a witness with a positive share seeing the timestamp and publication.
For unshare there is no need to establish prior visibility of the last
message. From the first timestamp, the operation can step. Every outcome
on a chain returns the last value and acquires its publication.

Save as `Owner.lean` and run `lake env lean -DwarningAsError=true Owner.lean`
after `lake build --wfail +Silmaril.SSA.WholeToken.Thms`.

```lean
module
import Silmaril.SSA.WholeToken.Thms

open SSA SSA.RAV SSA.WholeToken

-- Even with an invariant reserve and a current owner, the last value
-- can differ from a value this owner may read by CAS.
example (l : ℕ) :
    let h := CASDiscard.history l (.num 0) (.num 1)
    let V := RA.View.pt l 1
    let m := (whole l h).1.1
    Snapshot l h V ∧ V.ts l < h.lastTs ∧
      CASOutcomes.Step l (.num 1) (.num 1) V m (.inl (.num 0)) V m :=
  ⟨(stale l).1, (stale l).2.1, (stale l).2.2.2⟩

-- Every such snapshot permits unshare with the last value.
example (l : ℕ) (h : Hist ℕ) (V : RA.View ℕ) (s : Snapshot l h V) :
    ∃ U n, (Atomic.mach ℕ).ActStep ⟨.inr .unshare, (l, V)⟩
      (whole l h).1.1 ∅ (h.lastVal, U) n := by
  obtain ⟨chain, seen⟩ := (snapshot_iff l h V).1 s
  exact (unshare (m := (whole l h).1.1) (FMap.val_single_self ..) chain seen).1
```

## Changes since the historical matrix

The following historical tables cover public main through [`6da08fa53a`](https://github.com/hiloopai/silmaril-lean/commit/6da08fa53a527a4d2b9923b696c8b3192136ebdc),
16 December 2026, plus the [record corollaries](release.md#from-weakening-to-record-equations)
and [deterministic unit theorem](comparisons/revisions-dec16.md#one-outcome-for-a-deterministic-unit).
The starting point is the **evidence cutoff**
`bb9e1c6` in [#12621](https://github.com/hiloopai/silmaril-lean/pull/12621).
The cutoff precedes the merge of that guide. The numbered
[import tests](current-api.tsv) cover 125 merged proof PRs.
The earlier checks of [360 names](https://github.com/hiloopai/silmaril-lean/blob/d8f664f9c0474645416b137479ac83f52fdd1fc3/docs/projects/compilers/ssa-v2/current.md),
[400 names](https://github.com/hiloopai/silmaril-lean/blob/a74a59c11938f2dadd8fac6ca927e70c3ce40fa1/docs/projects/compilers/ssa-v2/current.md),
[512 names](https://github.com/hiloopai/silmaril-lean/blob/bb55b36f3311cd5135f8f317391a08d2fff109e9/docs/projects/compilers/ssa-v2/current.md)
and [841 names](https://github.com/hiloopai/silmaril-lean/blob/e420ddf5737a5484f6bb115f54d9f774badfbe9b/docs/projects/compilers/ssa-v2/current.md)
are reproducible at their own revisions.

### Decisions from the text audit

**Two final equations remain open in the release checklist.** Base
§4.11 and theory §1.9 say that label equations extend to a meet of
entry records and allow hiding an existential witness. Both conclusions
are semantically valid. The [remaining test](release.md#outstanding-statement-checks)
concerns syntactic derivability. The later concurrent calculus
takes both as rules. For the base calculus with the five standard
contracts, [one fresh-address comparison](release.md#from-weakening-to-record-equations)
would imply both. Its universal premise is false with an empty
region axiom table. Individual proofs can use protected names.

| Test | Result at this revision |
| --- | --- |
| [Base S4 and S13](release.md#base-weakening-insertion-and-sequencing) · #12692, #12698, #12714, #12718 | **S4 refuted even with two total premises.** The first test weakens allocation. The second retains the exact built-ins, adds one allocator and admits the 14 typed heap and two havoc rules. Even with a restricted receiver, no partial typing or equation survives at the specified assertions. Weakening (S2) also fails there. S13 uses sequencing laws and, for arbitrary label grades, representability. |
| [Base S2](comparisons/base-address-test.md) · #12695, #12705, #12713, #12733, #12737 | **[Refuted separately for all four judgments](comparisons/inline-independence.md)** with the five contracts, standard effects and empty equation table. [With the typed heap axioms and one extra allocator](comparisons/signature-weakening.md), all four can still fail. The exact five-action heap table remains open. Weakening all four judgments is equivalent to opening an equation of [constant labels](comparisons/base-abstraction.md) or [unused generators](comparisons/base-discard-name.md) at one fresh location. The earlier negative reflection test changes allocation. |
| [Base §1.9](release.md#base-19-record-equations) · #12716, #12731, #12736 | [Loop-free real heap labels](../../../Silmaril/SSA/RecordSaturation/README.md) satisfy both rules. Under the standard table, one entry, one unrestricted exit and four possible witness sorts suffice to test general hiding. A sound [allocator redirection](../../../Silmaril/SSA/BaseInsertion/Signature/RecordTests/README.md) cannot separate the final equations in sequential data contexts. |
| [S2 producer test](comparisons/base-isolated-cell.md) · #12741, #12744, #12746–51 | Remove the caller and frame. From one total nonblocking typing, test the equation at one fresh address. [Staged observations](comparisons/stage-isolated-observations.md) and [ghost key checks](comparisons/ghost-key-transfer.md) settle further cases, even when stronger retyping of the producer is impossible. |
| [§1.9 proof routes](comparisons/revisions-dec16.md#choosing-a-base-proof) · #12740, #12743, #12745, #12752–55 | Returning recursive heap labels satisfy both rules. Other proofs check the intermediate inferences or recover an argument from a witness and temporary cells. The minimal-heap reductions and failure of outcome-only reasoning with choice leave both unrestricted conclusions open. |
| [Later concurrent proofs](comparisons/revisions-dec16.md) · #12756, #12758 | The [port at 9ba67f0](../guides/ssa-krishnaswami-9ba.md) covers the atomic machine, four observations beside changing RA frames, erasure and unit predicates. These source files agree at 97309f8. **T5 singleton proved** for the new determinism predicate. Try the [heap split](comparisons/revisions-dec16.md#split-a-current-history-heap) or [scheduler client](comparisons/revisions-dec16.md#one-outcome-for-a-deterministic-unit). |
| [Sequential H1–H4](comparisons/data-implementation.md) · #12725, #12735 | **Proved with changes of data and logical sorts.** Carry `Der` forward with exact axiom images. Pull back outcomes and equations for sequential code safe in the reduct. [Validate one rewrite](#validate-a-sequential-rewrite-across-signatures) without assuming a source axiom. |
| [Dead store](../guides/ssa-dead-store-premise.md) · #12723 | **Single-value criterion refuted.** Havoc adds no exit at zero. Writing one loses an exit despite the same final heap. The corrected rule tests every value. |
| [Threaded S7 and S11](../guides/ssa-thread-s7.md) · #12689 | **All constructors indexed, directions have different answers.** Detach delay holds with inversion. Fork–join can lose typing in both directions. Inner effect transfer needs an already typed target. The outer whole-lock equation refutes unrestricted transfer of each promise. |
| [Sequential](coverage/sequential.md) · #12696 | Parameter reindexing suffices for the two denotation translations. Unit and abort refute the literal atomic round trip. Recovery up to equations holds. |
| [Heap models](coverage/models.md) · #12697, #12704, #12711 | Fractional inhale can block. One observable return suffices for the integer-loop Π⁰₂ lower bound. Reflection to simple equations fails even in finite proofs. |
| [Powerset S2–S6](../guides/ssa-powerset-structural.md) · #12724, #12728, #12730 | **Finite substitution proved** with the full predicate oracle. Under E1–E5 alone, typing inversion allows a separate existential prefix per disjunct. Requiring one shared prefix fails. [C3](comparisons/powerset-flowcharts.md) fails with varying guards even if every unit action is admitted somewhere (#12722). |
| [Nominal resumptions](../guides/ssa-nominal-resumptions.md) · #12721, #12726, #12729, #12732, #12734 | **Corrected coproduct proved** for a lawful complete Elgot base with final parameter coalgebras. Accessibility or a bounded display suffices. The early operations fail left unit. Individually invariant families obstruct cartesian strength. Without a bound, a neutral part precludes finality. |
| [Parallel and fork](coverage/parallel.md) · #12701, #12710, #12715 | Rebracketing preserves specified observations, including divergence, under the machine hypotheses. Literal associativity fails. Greatest safety with total clauses excludes blocking but permits divergence. Functional ghost observation implements the closed case split. Even in an enclosing program, exhale before divergence preserves closed outcomes under the adequacy premises. An open observer sees the release. |
| [Threaded laws](coverage/laws.md) · #12709, #12720 | Equal arrow grades characterize label meet as a greatest lower bound. Handle uniqueness allows a returned live handle. A refill can block under interference. Cancellation with a finite vector is valid under precision and availability. Measured simulation has a derivation. The one-round square suffices for equality of completed open-pool exits without a variant. It can still lose finite coverage. |
| [Concurrent machine](coverage/concurrency.md) · #12712, #12717 | At empty tokens, open equivalence of embedded trees gives fixed-frame agreement under the stated model laws. Removing the support bound can invalidate witness hiding. D9 needs safety of the right composite. Literal fork–join defeats outer transfer of every effect promise. |
| [Base semantics](coverage/base.md) · #12703 | Precise framed tests correct the informal ghost preconditions. Finite-vector replacement is valid. M12 identifies a unique total local result at one owned input. An unbounded countdown needs more than a natural rank. |

For the printed hypotheses and remaining conclusions see the
[28-note map](release.md#claims-in-the-28-notes) and
[outstanding checks](release.md#outstanding-statement-checks).

### Rule premises and counterexamples

| Claim | Decision and public clients |
| --- | --- |
| Base §1.9 · #12677, #12681, #12686 | [Branch selection, arrow extensionality and reset weakening](release.md#base-19-branch-arrow-and-reset) account for the intermediate terms. For reset weakening, two unit-grade laws suffice (#12694). [Variant simulation](release.md#base-19-simulation-with-a-decreasing-variant) avoids both inlined typings, which can fail simultaneously (#12690). On the standard heap with standard effects and an empty region axiom table, the square provides its own typings. Use `variant_iff` or `variant_ungraded_iff` to check the right endpoint. |
| Base S7 · #12669, #12670, #12676, #12684, #12719 | [One-sided typing](release.md#s7-and-eliminating-a-typing-premise) holds for the five root value contractions and four forward heap representations in the stated tables. [Introducing value binders](comparisons/base-bind-beta.md) works by substitution with a left inverse. [Fix β](comparisons/base-fix-beta.md) can lose all typings in either direction with active read-only invariance. |
| Base S7 · #12727, #12737 | [Fix naturality](comparisons/base-loop-naturality.md) can lose all typings in either direction. [Deleting an unused generator](comparisons/base-discard-name.md) preserves the exact typing. Swapping two generators can lose totality in either direction. Neither result gives parallel equation congruence. |
| Base S7 · #12739, #12741, #12742 | [Embedded value expansion](comparisons/base-value-expansion.md) and [contextual β](comparisons/base-fold-loop.md) work with active invariance. Refined fix β folds without that rule. [Disjoint parallel edits](comparisons/base-change-exits.md) give typing only. |
| Base S7 independence · #12679, #12685, #12687 | **Decided for general contracts.** Both [exchange typings](comparisons/base-s7.md#independence-of-the-two-commute-typings) are independent. For [replacement](comparisons/replace-failure.md), the specification typing is independent. The printed caller premise and producer typing imply the implementation typing. |
| Concurrent L1 · #12672, #12673, #12678, #12683 | [All five primitives](release.md#l1-and-the-two-havoc-rules) satisfy absorption. Exactly free can fail exchange. [Independence](release.md#independence-over-the-smaller-lean-table) tests a smaller signature and does not retract validity. |
| A5 · #12680 | [All three ownership tests](release.md#ownership-tests-in-the-standard-heap) refute nominal process refinement without the relevant owned part. Whole-heap equality can miss this failure. |
| RA locks · #12666, #12671 | [Dynamic standard exits](release.md#lock-claims-in-the-two-schedulers) satisfy supported framed contracts under the safety, initial reservation and current-view hypotheses. The parallel registry with discrete free flags has a different public-name requirement. |
| Heap monad §4.3 · #12688 | [Discard to the separating unit](#discard-in-the-local-heap-monad) is unique for total local computations. Pure discard needs empty footprints. Partiality adds one distinct bottom per footprint. |
| Sequential proofs §9.5 · #12674 | [Kleisli image at the syntactic base](sequential-acceptance.md#which-model-and-which-image) depends on the signature. A pure unit-to-zero signature is inside, a single effectful tick is outside. This says nothing by itself about equality of consequence. |

### Additions to the comparison in #12664

| Claim and public proof | Decision | Boundary |
| --- | --- | --- |
| [Native LetIter · #12662](../../../Silmaril/Calculi/SSABridge/Reflection/README.md) | **Equivalence at the translated signature.** The native abort extension preserves and reflects all intrinsic λ_iter equations for open terms and both endpoint bounds. It also tests λ_lab equality through `D`. | The historical test needs abort sequencing on both sides. The [worked examples](acceptance.md) combine the result with recursive MLIR (#12661) and total heap S8 (#12652). The partial separation (#12659) still applies. |
| [Sail lifetimes · #12663](../../../Silmaril/Machine/MemInterface/V2/Sail/LifetimeOwnership/README.md) | **Proved for finite admissible words.** CSL supplies exclusive byte permissions even across allocation and free. SC, synchronized RA and drained FIFO TSO agree on replies and the final heap. Both race checks pass. | Numeric single-byte tickets, successful fresh allocations and no reuse within the word. Replay gives a pinned path. It does not characterize all source schedules. |
| [Base S2, S7 at an observation · #12665](comparisons/base-coarse-observe.md) | **Directional.** Under functionality and the required resource, eliminating a head observation preserves the exact typing and yields an equation. Insertion can lose every typing even for a unit reply. | In the forwarding example, replacement as a last rule requires all caller environments to have empty name support. A different derivation preserves the equation. It does not separate the shifted endpoints. |
| [Parallel §§8.1, 9.4(d) · #12666](../../../Silmaril/SSA/RALockRegistry/README.md) | **Obstruction to a proposed extension.** A free lock's view key and guarded domain at exit must be public in the restricted outcome. Registering all legal keys can make the parallel post unsupported, excluding every exit. | The free flags carry the discrete action. The key-indexed family itself can respect permutations. The finite lock context of §8.1 excludes creation and hiding. See [the checklist](release.md#questions-distinct-from-these-obligations) for the later dynamic table. |

### Judgments and observations in the notes

| Claim and public proof | Decision | Boundary |
| --- | --- | --- |
| [Base S2, S7 · #12626](comparisons/base-total-exits.md) | **Proved on embedded λ_lab.** `producer` recovers a stronger fresh exit even when the private name escapes. Contextual stoup β in either direction preserves mode, contract, grade and the equation, even with total loops and active read-only invariance. | The producer certificate uses a total typing at the one-name exit. Ghost terms have [counterexamples](comparisons/base-invariant.md). |
| [Base S2, live names · #12649](comparisons/base-live-names.md) | **Restricted weakening.** At a one-name replacement site, a private name may survive in the result or the heap. For each inhabited input either preserve visible names under substitution or exhibit one unbound exit. Together with producer certificates this covers nested replacements. | The [isolated inline producer](comparisons/inline-independence.md) meets the necessary live-name condition. The extra interpretation respects all 123 rules and separates the endpoints. |
| [Base S2, S7 at a ghost binder · #12660](comparisons/base-inhale-new.md) | **Directional.** From an empty-heap location inhale derive generation at the same mode, exit and grade. The reverse can lose every typing. Recoding the producer can recover replacement equations even with live names. | Given ordinary transport of caller typings, final replacement is possible exactly when the original producer has a stronger total nonblocking typing. `Test.parallel` recovers a comparison by a different proof. |
| [Base S7 at a parallel head · #12635](comparisons/base-par-beta.md) | **Typing holds for embedded rewrites.** Either thread can change by any λ_lab equation. **Congruence fails.** Four typable spellings of one tree have four distinct equation classes. | Standard contracts, empty base table. On inhabited inputs the head forces partial mode and no effect promises. Ghost stoup β can lose all typings in either direction on either side. |
| [Threaded S8 · #12652](../guides/ssa-heap-total.md) | **Proved with one total typing on the standard heap.** Full λ_lab equality, either flag, region or label. Retains the contract and effects. | [Two partial typings fail for the inner flag](../guides/ssa-heap-cycles.md). Even [all eleven exchanges · #12659](../guides/ssa-heap-exchanges.md) fail. At least one of four cancellation laws is necessary. [Read-only partial typings suffice](comparisons/read-only-exits.md). The general partial outer case is open. [Two total typings can fail with other contracts](../guides/ssa-total-exits.md). |
| [Base M8 · #12638](../guides/ssa-finite-exchange.md) | **Restricted validity.** With separate preserved ownership and primitive exchange at every exposed pair, both prefixes total or both finitely branching in every frame suffice. | Mixing the two restrictions fails. Grades alone can hide a ghost action. [Semantic exchange with I9 and nonblocking](comparisons/actions.md) holds. General derivability under I9 fails. |
| [Base §4.9, M9 · #12632](comparisons/resources.md#m9-and-the-rule-for-loops) | **Negative for uniform derivability.** Even the local removal equation, valid in the token model, is underivable with either the bare table or the extra valid round premise. Registering refill derives removal and the loop conclusion. | [#12623](comparisons/reset-separation.md) needs the added premise for the loop separation. Semantic M9 [holds](comparisons/reset-reflection.md) with precision, the round premise and either endpoint typing. |
| [Base M9 at the fixed standard contracts · #12657](comparisons/standard-reset.md) | **Local removal fails in the empty equation table.** A precise predicate on three addresses gives typed endpoints with equal nominal outcomes and no removal derivation. | No total deterministic map can absorb that reset there. The separating observer accepts loop instances with a derivable premise. The [later loop counterexample](comparisons/standard-reset-loop.md) refutes admissibility at this table. |
| [Historical powerset C1 · #12641](../guides/ssa-powerset-c1.md) | **Reflection fails.** One call with two ghost arguments gives a finite guarded proof at two independently typable endpoints but no finite §4 proof, even pointwise. The equation holds in every §6 implementation. | Also excludes abstract classes with the framed guard law. Intersection of semantic exit guarantees obstructs unconditional completeness even at reflexivity. §7.4 leaves the class unspecified. Optional extensionality changes the rules. |
| [Concurrent L1, §§4.8, 4.11–12 · #12628, #12634, #12643, #12650, #12655](concurrent.md#havoc-in-the-original-concurrent-table) | **Partial derivability.** The table separates exchange from absorption by action, size and equation flag. Use `response_iff` to reduce all frames and typed suffixes to one unframed return. | A single existential formula cover requires a uniform size bound. The family of bounded allocation proofs gives unrestricted semantic pool equality. It supplies no single unrestricted derivation. Free can fail exchange. |
| [Concurrent model §5.8, L3a · #12648](comparisons/nonblocking-paths.md) | **Proved.** Nonblocking tests completion on the same covered finite path, even with repeated observer states. Recording history is allowed in the universal test. | Completion can change the thread run and may diverge. It does not promise a return or extension of every execution. |
| [Single-action nonblocking · #12656](comparisons/nonblocking-paths.md#one-action-and-the-additive-reset) | **Exact frame condition.** For a primitive followed by return, each fitting frame and finite name avoidance set must admit some frame-preserving step. | A reset on additive resources always has a successor but fails this test. Adding the option to stay put passes the test without making the action persistent. |
| [K2 · #12654](../guides/ssa-pool-names.md) | **Nominal agreement. Literal converse false.** The pool avoids unused lock names that the scheduler tree may allocate. The differing exits agree under name restriction. | For one allocating thread, literal equality at all exits holds exactly when the machine state supports the entire lock domain. Two allocations can separate literal exits even from an empty table. |
| [Pool uniformity · #12642](../guides/ssa-local-divergence.md#directly-typed-standard-labels) | **Restricted on the standard heap.** An inner derivation of the projected round square gives full loop equality. A semantic pool square plus finite ghost alternatives in both rounds and the exit gives both directions of `DivAt`. | The latter preserves divergence at the specified observer state. It says nothing about infinitely many marked moves. A typed inhale can have infinitely many alternatives. The [general negative result](corrections.md#pool-uniformity) uses another machine. |
| [P4/T3, uniform representation · #12637](comparisons/contexts.md#uniform-representation-fails-in-the-parametric-calculus) | **False even for closed outcomes.** In a parametric model, one frame and three syntactic substitutions suffice. No single safe non-stopping program with holes preserves even the possibility of a return across all three. | This leaves the standard heap by itself separate. The soundness implication for derivable equations stands. The [P6 converse](concurrent.md#adequacy) has its own refutation. |
| [Parallel §§8.7–8, 9.4 · #12629, #12636](../../../Silmaril/SSA/RALockTranslation/README.md#agreement-for-whole-threads) | **Restricted agreement.** `plain_implies_tracked` transfers an admissible triple forward for all initial known sets. `covered_iff` also reflects it with determinate gives and either no allocation or bounded hidden names at takes. `covered_plan` transports a registered plan. | Postconditions forget the final known set. [Completed handoff](../../../Silmaril/SSA/RALockTranslation/README.md#what-crosses-a-release) transfers the same guarded heap and latest value. It requires the reserved view and a valid split. A triple alone supplies neither delivery nor progress. |
| [All initial known sets · #12647](../../../Silmaril/SSA/RALockTranslation/README.md#allocation-before-acquisition) | **Unconditional transfer fails.** Allocate before taking a one-cell lock. The §8.8 post holds for all initial known sets but fails under §8.7 and local RA, even with a balanced plan. | The loan can contain a pointer to the new private cell. In a named execution an existing history protects its names from later binders. The uninterrupted read result uses that history. |
| [Named critical read · #12651](../../../Silmaril/SSA/RALockTranslation/README.md#exact-outcomes-of-a-named-critical-read) | **Exact exits without interference.** With a free lock, any message at or beyond both input timestamps can supply the reply. Release leaves both views at their join with the message view. | Requires well-formed history and distinct keys. Either current view forces the latest message. `stale_lock` shows why the free bit alone is insufficient. |

### Comparisons of models and languages

| Claim and public proof | Decision | Boundary |
| --- | --- | --- |
| [Freyd categories · #12658](../guides/ssa-freyd-action.md) | **Both presentations over a fixed distributive base.** `roundTrip_eq` recovers the action exactly. `nativeEquivalence` and `comparisonEquiv` identify the native category up to isomorphism respecting its comparisons and pure functor. | `representable_iff` requires central tensor comparisons and preservation of finite coproducts. [Noncentral comparisons can fail](../guides/ssa-freyd-action.md#limits) even for distributive models. This comparison adds no iteration operator. |
| [Model classes · #12633](../guides/ssa-unconditional-consequence.md) | **Premise-free validity differs over Set.** Removing a repeated scan is valid in every strong Elgot monad on Set. An indexed Elgot Freyd model on Set separates the open terms. Their only impure construct is iteration. | Finite input restores this rewrite. On the [ideal background · #12624](../guides/ssa-principal-consequence.md), any unconditional counterexample transfers to a monadic model on the same base and signature. |
| [RA and Dvir–Kammar–Lahav traces · #12631](comparisons/ra-release.md) | **Strict implication.** Exact framed refinement implies concrete and abstract trace inclusion for branching acquire reads followed by a reply-dependent finite list of release writes. Both converses fail, even hiding the final reader. | `one_packing_iff` quantifies over all admissible snapshots and starting views. A single compact clock packing at one state can miss a write. |
| [Alternating reads and writes · #12645](comparisons/ra-sequence.md) | **Exact characterization.** On all compatible finite histories, framed refinement is inclusion of uninterrupted evaluations preserving the complete final memory, view and result. Write-read elimination also holds under interruptions. | [Silmaril proves interrupted inclusion for the abstract traces of Dvir, Kammar and Lahav](comparisons/ra-interference.md). For concrete traces it holds with one key and fails with two. Even both inclusions together do not imply all-history exact refinement. |
| [Write-write elimination · #12653](comparisons/ra-overwrite.md) | **Valid in DKL abstract traces with Absorb.** The other nine rules together are insufficient. Concrete trace sets are disjoint. Pinned exact refinement fails even for identical payloads. | With at least one compatible part in the precondition, framed refinement of release lists forces the same ordered writes and result. The abstract law cannot justify deleting a history entry in that model. |
| [Let equations · #12640](../../../Silmaril/Calculi/SSABridge/Dataflow/README.md) | **Preservation and reflection.** One normal form tests λ_iter, λ_lab and the specified native equations for open expressions, two-arm dispatch and seeded feedback. | LetCase covers the open interfaces. LetParIter requires pure operands at every fork for reflection. Effectful sharing matters. `Counter.separation` distinguishes parallel and serial execution. |
| [Nested indexed λSSA · #12644](../guides/indexed-lambda-ssa-nested.md) | **Both directions at every depth.** Binary expansion preserves and reflects possible returns, faults, divergence, exact resumption traces and weak interaction trees. The candidate tests allow independent targets. | Literal inversion on canonical quotations. Arbitrary spellings invert modulo equal expansion. The operational theorems need no typing. Historical equation rules are a different test. |
| [Capturing MLIR · #12639](../guides/mlir-ssa-ordered-captures.md) | **Proved for typed `SCF.IfWhile.Program`.** Pass captures explicitly. Compare the full ordered observations of the resulting λ_iter term. | This grammar fixes where captures can occur. [Arbitrarily nested grouped loops](../guides/mlir-ssa-ordered-traces.md) use explicit inputs. Neither grammar includes arbitrary dialect invocation. |
| [Recursive MLIR captures · #12661](../guides/mlir-ssa-recursive-captures.md) | **Both directions at arbitrary depth.** Close the recursive SCF blocks or quote them as isolated indexed MLIR terms. Test ordered observations of the lowered λ_iter program, including silent and productive infinite runs. | The quote/decode inverse uses the generated signature. `Indexed.satisfaction` and `presented_iff` compare observation sets in the packed model. A capture error can preserve the final result while changing the calls. |
| [Sail and source CSL · #12630](../../../Silmaril/Machine/MemInterface/V2/Sail/RangeOwnership/README.md) | **Proved for split ranges.** An unlocked two-byte program has both source typings, exclusive claims and race freedom under both policies. Either write order reaches ordered readback after join when the addresses fit. | The source proof generates permissions for a certified fragment. A general mixed request handler need not have this certificate. |
| [Scheduled copy · #12646](../../../Silmaril/Machine/MemInterface/V2/Sail/RangeOwnership/Copy/README.md) | **Proved for any unrolled length.** A child copies the bound replies from a source range while its parent writes a separate byte. Every completed raw run preserves the frame and has the specified final bytes. | Exact encoding, visible owned bytes, disjoint ranges and an admissible start. `runs` constructs a witness at positive length with fitting addresses and a fresh child ID. |
| [Sail mixed accesses · #12627](../../../Silmaril/Machine/MemInterface/V2/Sail/FutexDRF/Limits/README.md) | **Negative outside the protection premises.** Aliasing a lock word can separate weak and SC results. An initially absent byte needs an earlier plain store before a successful access. | Actual prefixes can agree while an infeasible success offer causes full conflict UB. Raw handler errors, issue-time faults and failed comparisons have different tests. |

## Validate a sequential rewrite across signatures

Suppose a library call and its replacement have an exact equation
proof after translation. To use it in the source model, supply the
target model laws, the source machine's identification with the reduct
and fault freedom of both source terms on every admitted framed input.
[The validation corollaries](../../../Silmaril/SSA/DataImplementation/Validation/Thms.lean)
give semantic equality with both partial typings. They leave source
derivability and totality separate.

In this [heap example](comparisons/data-implementation.md#clients)
a data sort and a logical sort both map to optional heap values.
The call returns its argument. The target proof uses two β rules.
The client never assumes the echo law in the source theory.
Save it as `Validate.lean`.

```lean
module
import Silmaril.SSA.DataImplementation.Validation.Thms
import Silmaril.SSA.DataImplementation.HeapExample.Thms

open SSA SSA.Ref SSA.Ref.DataImplementation HeapExample

-- Check the target contracts. Its region axiom table is empty.
private theorem checked : ImplementationMaps.ValidModel (Std.specs ℕ) :=
  ⟨Std.equivariant, Std.noInvent, Heap.w1, Std.w2, Std.specs_valid, fun _ _ _ _ h => h.elim⟩

private theorem safe_return : SafeReg returning .emp := by
  intro γ _ _ _ _ _
  simp only [returning, RTm.den]
  exact Machine.not_faults_ret (M := model.M)

-- Both programs are sequential. The installed call is safe even in a frame.
example : EqReg (.arr data .emp Fx.one) calling returning .emp :=
  values.validate_region calls rfl checked trivial trivial (safe_calling _) safe_return equation_image

-- Use the same target proof under a binder.
example : EqLab (.arr data .emp Fx.one) calling.lam returning.lam (.arr data .emp Fx.one) :=
  values.validate_label calls rfl checked trivial trivial
    (fun γ x => safe_calling .emp (γ, x)) (fun γ x => safe_return (γ, x)) (.congLam equation_image)

#print axioms Values.validate_region
#print axioms Values.validate_label
```

```sh
lake build --wfail +Silmaril.SSA.DataImplementation.Validation.Thms +Silmaril.SSA.DataImplementation.HeapExample.Thms
lake env lean -DwarningAsError=true Validate.lean
```

## Discard in the local heap monad

The last remark of `heap-monad.md` §4.3 concerns arrows **to the
separating unit**. In the pure slice, arrows preserve footprints and
the unit has empty footprint. The total local monad can relinquish
the owned cells. [`totalUnitIso`](../../../Silmaril/SSA/HeapDiscard/Thms.lean)
identifies its computation object at the unit with the terminal family.
In the partial monad (§4.5) each footprint permits either relinquishing
the cells or bottom. An inhabitant of the source family witnesses that
the two arrows below differ.

```lean
module
import Silmaril.SSA.HeapDiscard.Thms

open Silmaril.SSA Silmaril.SSA.HeapSlice Silmaril.SSA.HeapLocal

example (X : HeapSlice.Obj ℕ) (x : X) (hx : X.fp x ≠ SSA.SepAlg.emp) :
    ¬ Nonempty (Hom X (HeapSlice.unit ℕ (SSA.Heap ℕ))) :=
  fun h => hx ((pure_discard_iff X).mp h x)

example (X : HeapSlice.Obj ℕ) (f : Hom X (T false (HeapSlice.unit ℕ (SSA.Heap ℕ)))) :
    f = discard false X := eq_discard f

example (X : HeapSlice.Obj ℕ) (x : X) :
    discard true X ≠ undefinedDiscard X := partial_discard_ne X x
```

## EEC† duality and purity

Krishnaswami's [purity remark](../../../Silmaril/SSA/Krishnaswami/EEC/DualEqv/Defs.lean)
concerns the test on **syntax**. `Cmp.isPure_dc` preserves the test.
Here is the missing reverse-direction counterexample as a
[public theorem](../../../Silmaril/SSA/CalculiTranslations/Purity.lean).
Apply a linear identity to an abort. Linear application fails the test.
Dualizing substitutes into the abort, which drops the application.
The value context contains the empty type. This gives no separating
runtime input and leaves [equational involution](comparisons/translations.md)
intact.

```lean
module
import Silmaril.SSA.CalculiTranslations.Thms

open SSA.EEC

example (S : SSA.Sig) (P : CTy S.Base) :
    ∃ t : Cmp S [.zero] (some P) P, t.isPure = false ∧ t.dc.isPure = true :=
  SSA.CalculiTranslations.dual_does_not_reflect_purity S P
```

## Check the public imports

Each row of [current-api.tsv](current-api.tsv) gives a test or a merged
proof PR number, the **one** import to use, a namespace and names relative
to it. For the numbered rows the two jobs `CI` and `lean / check on prove`
succeeded on the corresponding PR head. The earlier
[fixed revisions and kernel replay](checks.md) are separate.
In particular [#12595](https://github.com/hiloopai/silmaril-lean/pull/12595)
has a [later check on 17 unchanged files](https://github.com/hiloopai/silmaril-lean/actions/runs/49723108562/job/153171224249).
It has no successful ready-state proof job of its own.
The `embedded-fix` row is also unnumbered.
[#12742](https://github.com/hiloopai/silmaril-lean/pull/12742) skipped Lean on the PR.
The identical squash tree passed [Lean](https://github.com/hiloopai/silmaril-lean/actions/runs/49774917791/job/153343124307)
and [CI](https://github.com/hiloopai/silmaril-lean/actions/runs/49774917791/job/153347896004) after merge.

Run the [status checker](../../../tests/ssa/krishnaswami/check_current.py)
from the repository root with Python 3 and the pinned Lean toolchain.

```sh
lake env python3 tests/ssa/krishnaswami/check_current.py
```

Expect **1245 names, 257 individual imports, 109 worked examples**. Set `JOBS` to run
several Lean processes concurrently. The example count is for this
revision. If a linked page gains clients, the checker also runs those.
The checks run in three stages.

1. Verifies the notice, index digests, source paths represented by
   public headers, the 28 keys in the release guide and the 1,009
   contiguous source intervals. No source checkout is required.
2. Builds the selected imports, example dependencies and original
   umbrella with warnings fatal. This includes SQLite and machine
   libraries. It checks the [217 selected pinned names](declarations.tsv)
   through the umbrella and each current list with **only its own
   import**. Separate Lean processes prevent one import masking another.
3. Runs the standalone examples listed in the script with their
   own imports. It checks transitive axioms of the selected names,
   the named theorems in [clients](clients.md) and [acceptance](acceptance.md)
   and all explicit `#print axioms` queries. Only `propext`,
   `Classical.choice` and `Quot.sound` are permitted.

To check only the source inventory, run
`python3 tests/ssa/krishnaswami/check_current.py --indices`.
If you have a local source repository, add `--source PATH` to
verify the pinned Lean tree, the 545 tracked paths and the length
of every note directly from the Git objects. This reads the pinned
commit regardless of the checked-out branch.

The separate [pinned axiom audit](../../../tests/ssa/krishnaswami/Audit.lean)
checks the whole original port, including private proofs. After building
the umbrella, run

```sh
lake env lean -DwarningAsError=true tests/ssa/krishnaswami/Audit.lean
```

For **fresh kernel replay** of the two validation corollaries and their
dependencies, run the following. It is a separate check from seeing
the public names, compiling the examples or inspecting their axioms.

```sh
m=Silmaril.SSA.DataImplementation.Validation.Thms
lake build --wfail +$m
make check CHECK_TARGETS=+$m
lake env leanchecker --fresh $m
```

For the [view and ownership tests](#what-a-whole-atomic-token-proves)
use `m=Silmaril.SSA.WholeToken.Thms`. To check the transitive axioms
of the whole topic, including private proofs, run
`lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 WholeToken`.
The zero counts original source topics. This import adds independent
Silmaril results.

For the [record corollaries](release.md#from-weakening-to-record-equations)
use the same commands with `m=Silmaril.SSA.BaseRuleRepair.Protected.Thms`.
For concurrent T5 use `m=Silmaril.SSA.EffectResults.Unit.Thms`.
The earlier record certificate uses `m=Silmaril.SSA.BaseRuleRepair.Footprints.Thms`.
[Previous replay commands](https://github.com/hiloopai/silmaril-lean/blob/bb55b36f3311cd5135f8f317391a08d2fff109e9/docs/projects/compilers/ssa-v2/current.md#check-the-public-imports)
cover purity, recursive MLIR, havoc and the variant test. For the
recursive capture example with `#guard` in a `module` file, also
add `meta import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Chunks.Thms`
so elaboration can evaluate the trace lists.

### Maintaining this guide

After a batch of proofs merges, pick a public main commit. Compare
quantifiers, judgments and observations with the cited note. Add the
decision here and a single-import row, then revise the
[release checklist](release.md#release-checklist) and run the examples.
Date the comparison separately from any larger kernel replay. A missing
premise or counterexample changes the decision even if the import still
works. Keep the three source indices and the notice fixed.
