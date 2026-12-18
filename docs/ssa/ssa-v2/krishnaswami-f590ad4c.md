# Which steps and moves can the lazy observer match?

**18 December 2026 · SSA-v2 through `f590ad4c`.**
[Neel Krishnaswami][notice] proves that a guarded step of the real
round pool has a matching lazy step. He also proves the continuation
case and five kinds of move by a thread running beside the round.
Full forward progress and standard loop uniformity remain open.

| To use | Import |
| --- | --- |
| The current collection | [`Silmaril.SSA.KrishnaswamiCurrent.Thms`][current] |
| Exactly this collection | [`Silmaril.SSA.KrishnaswamiF590ad4c.Thms`][root] |
| Only the split simulation and its dependencies | [`Silmaril.SSA.KrishnaswamiSplitTransitions.Thms`][steps] |
| The frozen probe and continuation edition | [`Silmaril.SSA.Krishnaswami4e6bef02.Thms`][probe] |

These imports are optional. The [Lake settings and default targets][lake]
and the [umbrella imports][umbrella] are unchanged. The existing
`Silmaril.SSA.+` glob includes the new header in the default build.
The pinned collection re-exports the probe edition. It leaves historical
kernel names in place, including earlier forms of the same proposition.
For equational soundness, see the [two routes to both schedulers][sound]
and their rule exclusions.

## Choose the relation before applying a theorem

During a loop round, the *rest* consists of the threads beside the
round. The lazy observer keeps a table of its own, including copies
of entries in the real pool. A stand-in is a name reserved for a
later binding. The relation records a permutation, a list of
stand-ins and predictions, and which parts of the two pools agree.

| Revisions and guide | What Krishnaswami changes or proves |
| --- | --- |
| [`e2a996fe`](krishnaswami-free-shown.md), [`15c66f83`](krishnaswami-forward-step.md) | Revise the displayed heap when a held share leaves the rest. Match a round step for that observer. |
| [`0ec8184a`, `30ccd958`](krishnaswami-forward-heap.md) | Track the real rest product and recover heap compatibility from products and the lazy invariant. |
| [`cf4d4394`](krishnaswami-stage-invariant.md), [`f0941925`](krishnaswami-fwd-env-rest.md) | Frame chains of takes, state a stage invariant, and prove the quiet and fork thread cases. |
| [`086d6bf5`, `96c4f21a`](krishnaswami-forward-names.md) | Separate keys and tokens from free or private names, then constrain the unmade names and revise the invariant. |
| [`13afee2b`, `3d458426`](krishnaswami-forward-threads.md) | Prove lock creation and detach, then strengthen the relation on private slots. The stop case still needs `FtsGapOk`. |
| [`f590ad4c` core](krishnaswami-split-s3.md) and [transitions](krishnaswami-split-transitions.md) | Split weak and strong states, require private thread keys and distinct stand-ins, and prove the guarded stop case. |

In `SSA.Vf590ad4c.SC.Pool`, [`FwdAtW`][state] is the weak predicate.
Strong `FwdAt` also constrains dirty free lock copies. At fixed states
and parameters, Silmaril's [`FwdAt.iff_previous`][bridge] gives an exact
test for strengthening the `3d458426` relation. The **first** components
of the prediction list must be distinct and the rest's own thread
table domain must be private. Distinct second components alone do not
suffice. [A client][return] separates the two relations with
`[(1,2),(1,3)]`. It makes no reachability claim for that list.

### Can a historical obstruction refute the revised statement?

In Silmaril's [stopped-thread join example][join], the liberal part
holds a token at a private name. This is an independent variant of
Krishnaswami's lock-release objection. Here the same states satisfy
the relation used in the old obligation and fail even the new weak
relation. The contradiction uses the single field `privTk`.

```lean
module
import Silmaril.SSA.KrishnaswamiF590ad4c.Thms

#check SSA.V4e6bef02.SC.Pool.fwdMoveContOk
#check SSA.Vf590ad4c.SC.Pool.fwdMoveContOk
#check SSA.Vf590ad4c.SC.Pool.FwdAt.iff_previous

namespace SSA.Vf0941925.SC.Pool.AfterNode

open OldMake (M sem Rs own d D)
attribute [local instance] OldMake.unitWorld OldMake.unitSep OldMake.partSep OldMake.tokSep envAction

example :
    SSA.V0ec8184a.SC.Pool.FwdAt M sem E own D Rs F id d 1 [] ⟨∅⟩ x (D, real, q handle) left ∧
    ¬ SSA.Vf590ad4c.SC.Pool.FwdAtW M sem E own D Rs F id d 1 [] ⟨∅⟩ x (D, real, q handle) left :=
  ⟨related, fun h => excluded h.privTk⟩

end SSA.Vf0941925.SC.Pool.AfterNode
```

The other historical example, an old thread forking at a round key,
violates `keyFree`. Excluding these states leaves both general
environment obligations to be proved.

## What does a match guarantee?

* **Round step.** `fwdStepOk` uses `FwdHyp`, strongly related states,
  the real step, `CopyKept` and safe lazy actions. If the real rest
  was occupied, the real result table must be empty after the step.
  One lazy step leaves the environment, rest and prediction list
  unchanged and yields a strong endpoint.
* **Move.** `FwdMoveTo` matches the first Boolean mark, allows an
  unmarked tail and gives a strong endpoint. The new permutation
  agrees with the old one on real known names whose old images were
  already known to the lazy pool. `fwdMoveContOk` handles collection.
  The proved thread cases are quiet action, fork, lock creation, stop
  and detach. For a stop at `a`, the guard requires `θ a ∈ x.priv`.
* **Stage.** [`fwdRunOk_of`][run] assumes `S4KeepOk`. The resulting
  run obligation still requires step and move premises across
  environments, the chain and refinement hypotheses and conditions
  on results. Matching the mark alone does not identify a collection.

The [composition client][client] needs **15 further premises** at fixed
parameters. Four concern old threads and the underlying environment.
Join needs two, acquire three, release four and destroy two. See the
[exact list](krishnaswami-split-transitions.md#what-remains-conditional).
General binding and flushing, establishment and preservation of the
stage invariant, and construction of an infinite run with the required
progress are separate obligations.

## The later §4.15 notes

The last Lean commit is `f590ad4c25f3d06f230ba6003979ce238038d957`.
The later reading of §4.15 is `b8884ccbb1015da71537e83bd9d5c1c0ff11c642`.
Both have Lean tree `38c5cd68c3c9c07a845ecc2dd12fcfccfed8c9b4`.
The [pin table][pins] records both tree IDs at each intervening commit.

Use the separate [StageLink status guide][stage]
([#13279](https://github.com/hiloopai/silmaril-lean/pull/13279)) for
Silmaril's independent return and re-entry proofs. It distinguishes
the conditional stage reductions, feedback and batching results from
the remaining progress and infinite-run questions.
[StagePrefix](comparisons/stage-prefix.md) treats first collection
on an already gated lazy run. [StageValid](comparisons/stage-valid.md)
derives empty outboxes and action safety for the suffix from state
validity at collection.

For a single loop thread with reserved ID (`t ∈ D`), assume `W1`
and both `Sound` and `Inf` at the original start.
[`SSA.Pool.StageBatch.eventually_inf`][batch] gives a threshold
`n > 0` such that for every batch width `m ≥ n`, the system starting
with the gate shut admits a run with infinitely many marked moves.
Preserving a prescribed infinite schedule and extending the result
to general starting configurations remain open. In the
[countdown example][countdown], width `m` works for input `k`
exactly when `k < m`. No single width works for every input, even with
the body and observer fixed.

These independent Silmaril results are outside the cumulative import
and the author counts below. Declaration coverage does not establish
every claim in the notes.

## Declaration coverage

The [compiler inventories][counts] give the counts and SHA-256
fingerprints for every Lean tree. Each row is a full source import.
Rows overlap and should not be added to count theorems.

Across all 12 rows, **22,023 distinct source names with locations**
select **23,039 public names**. A revised statement can have several
targets over time. Of the 1,469 targets added to the preceding
inventory, the last row selects only 626. In all, 1,082 of the
23,039 targets are historical at that pin. All remain publicly available.

* **Records** and **theorems** count compiler entries, including private
  and generated declarations. **Graph** counts distinct names before
  expanding internal definitions.
* **Locations** counts occurrences with source ranges. **Names** counts
  their distinct names. **Values** counts definitions among those names.
* Each pin also has 228 declarations for `CDerOn` and `CStep`
  (two inductives with 113 constructors each) and the indicated
  **helpers** reached from types, values and recursor rules.
  **Distinct** and **compared** include these two groups. Eight
  names occur at two locations each.

| Pin | Modules | Records | Theorems | Graph | Locations | Names | Values | Helpers | Distinct | Compared |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `4e6bef02` | 988 | 39,520 | 25,155 | 38,826 | 21,578 | 21,570 | 3,360 | 415 | 22,213 | 22,221 |
| `e2a996fe` | 988 | 39,523 | 25,158 | 38,829 | 21,581 | 21,573 | 3,360 | 415 | 22,216 | 22,224 |
| `15c66f83` | 1,009 | 39,679 | 25,281 | 38,974 | 21,681 | 21,673 | 3,383 | 415 | 22,316 | 22,324 |
| `0ec8184a` | 1,010 | 39,672 | 25,275 | 38,972 | 21,683 | 21,675 | 3,383 | 415 | 22,318 | 22,326 |
| `30ccd958` | 1,012 | 39,815 | 25,358 | 39,115 | 21,704 | 21,696 | 3,392 | 436 | 22,360 | 22,368 |
| `cf4d4394` | 1,014 | 39,896 | 25,383 | 39,196 | 21,752 | 21,744 | 3,411 | 436 | 22,408 | 22,416 |
| `f0941925` | 1,025 | 39,953 | 25,433 | 39,253 | 21,790 | 21,782 | 3,416 | 436 | 22,446 | 22,454 |
| `086d6bf5` | 1,026 | 40,004 | 25,484 | 39,304 | 21,812 | 21,804 | 3,416 | 436 | 22,468 | 22,476 |
| `96c4f21a` | 1,026 | 40,016 | 25,496 | 39,316 | 21,823 | 21,815 | 3,416 | 436 | 22,479 | 22,487 |
| `13afee2b` | 1,045 | 40,180 | 25,624 | 39,480 | 21,945 | 21,937 | 3,443 | 436 | 22,601 | 22,609 |
| `3d458426` | 1,046 | 40,206 | 25,649 | 39,506 | 21,968 | 21,960 | 3,444 | 436 | 22,624 | 22,632 |
| `f590ad4c` | 1,046 | 40,199 | 25,642 | 39,499 | 21,965 | 21,957 | 3,441 | 436 | 22,621 | 22,629 |

Each source name has its own target within a pin. The comparison
checks the declaration kind, universes, binders, type, definition
value and ordered recursor rules, as applicable. It permits kernel
definitional equality and [documented translations][limits] for
parser descriptors and grouped model records. The four generated
equation lemmas listed there are checked in the private environment.
Proof terms may differ. A fresh replay checks the proofs themselves.

### The split under both compilers

The [split inventory][split] compares **259 affected records**,
including 239 with locations and 20 generated records. The 95
theorems use **2,347 named SSA theorem references**, counted once
per referenced name per proof. The core contributes 83 records and
40 uses. The other 176 records contribute 2,307 uses.

The [owner and proof replay][replay] checks the hidden implementations,
three independent comparisons and the split clients. Each order replays
655 roots and 12,925 records, with 72 identical generated repeats.

The [operator check][operators] keeps the native spellings distinct.
There are 116 finite-set unions in 21 core records and 208 in 38
transition records. Both kernels check the enclosing terms. Only
complete, typed applications with matching universes, carrier,
instance and operands can change spelling. The two native digests
are different. Each compiler's translated stream must match the
other compiler's native stream byte for byte. In the full
inventories, maxima on `Nat` and `SSA.RA.View`
retain their spelling. No bare union, intersection or instance alias
is used by this checker.

### What survives from the earlier import?

The [export check][owners] compares all **80,677 effective public
names in 5,055 Silmaril modules** exported by `4e6bef02`. Both the
kernel record and the declaring module agree, through the pinned
import alone and with the component imports loaded in reverse first.

The private owner check starts from all 7,710 entries added since
`710257e1` and follows their dependencies. In both orders it finds
16,542 active names and 4,092 identical repeated entries. As in the
[preceding check][earlier-owners], 96 older generated equation names
have different proofs of the same types. None is active in this
dependency set. The axiom audit includes those proofs.

| Silmaril import | Families | Theorem headers | SSA modules | Compiler entries | Theorem entries |
| --- | ---: | ---: | ---: | ---: | ---: |
| `4e6bef02` | 128 | 3,383 | 8,007 | 143,139 | 103,076 |
| `F590ad4c` | 138 | 3,705 | 8,736 | 149,281 | 108,395 |

These are **Silmaril build counts**. They include historical versions,
private proofs, generated declarations and independent comparisons.
The header count includes the edition roots and the three
`KrishnaswamiFwdEnvRest.Comparison` headers. Use the source table
above for Krishnaswami's inventory.

At the last pin, 22,149 of the 22,629 type comparisons agree
structurally after translation and 480 need kernel definitional
equality. For values the counts are 2,638 structural matches, 1,110
definitional matches and one parser translation. Another 85 records
compare recursor rules. These counts include generated helpers.

## Attribution and checks

Krishnaswami wrote the upstream Lean development and proofs.
Silmaril publishes the adaptation with his permission. It supplies
versioned names, public headers with private proof imports, comparisons
between revisions, clients and verification tools. See the
[notice][notice] and [scholarly references](papers.md), including
Jad Ghalayini and Neel Krishnaswami's work on λSSA.

[Reproduce the checks][tests] from the Silmaril root. Public checks
need only this checkout and its pinned dependencies. Source checks
also need Krishnaswami's pinned Git history and Lean build inputs.
The source compiler is Lean 4.34.0, commit
`293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`. Silmaril uses
`nightly-2026-11-05`, commit
`67dafde474fbaf278d6d7f822068549bf6e532fa`. The comparison trusts
the two compilers and the external libraries in their pinned manifests.
The unchanged source builds with warnings, including deprecations.
Silmaril builds the edition and clients with warnings fatal.

The eleven new source inventories match in both orders, giving
246,945 comparisons per order. For this release, all
[32 earlier inventories][frozen] were also checked with the typed
operator traversal. Each pin produced byte-identical reports through
its historical root and both new orders, covering 691,914 occurrences
per order. The source command for this edition repeats the last of
those inventories, `4e6bef02`, alongside the eleven new ones.

The public check reasserts the 13
historical closure counts, compiles **42 client and fixture modules**
with their original imports and in both cumulative orders, and
checks the example in this guide. It permits only `propext`,
`Classical.choice` and `Quot.sound` as transitive axioms. Fresh
kernel replay covers the frozen probe edition, this edition and
`Current`. The same check is available separately on each original
Lean import.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[current]: ../../../Silmaril/SSA/KrishnaswamiCurrent/Thms.lean
[root]: ../../../Silmaril/SSA/KrishnaswamiF590ad4c/Thms.lean
[lake]: ../../../lakefile.toml
[umbrella]: ../../../Silmaril.lean
[steps]: ../../../Silmaril/SSA/KrishnaswamiSplitTransitions/Thms.lean
[probe]: krishnaswami-4e6bef02.md
[sound]: krishnaswami-4648594c.md#two-routes-from-an-equation-to-both-schedulers
[state]: ../../../Silmaril/SSA/KrishnaswamiSplitS3/Thread/PoolLazyFwd/Defs.lean
[bridge]: ../../../Silmaril/SSA/KrishnaswamiSplitTransitions/Comparison/Thms.lean
[return]: ../../../tests/ssa/split-transitions/Return.lean
[join]: ../../../Silmaril/SSA/KrishnaswamiFwdEnvRest/Comparison/Join/Thms.lean
[run]: ../../../Silmaril/SSA/KrishnaswamiSplitTransitions/Thread/PoolLazyS4Inv/Thms.lean
[client]: ../../../tests/ssa/split-transitions/Clients.lean
[stage]: comparisons/stage-link.md#status-of-the-full-argument-at-the-pin
[batch]: https://github.com/hiloopai/silmaril-lean/blob/d77be2f36d1d5bc3a375e4269ebd0b51e0bd29ab/docs/ssa/ssa-v2/comparisons/stage-batch.md#choosing-a-batch
[countdown]: https://github.com/hiloopai/silmaril-lean/blob/d77be2f36d1d5bc3a375e4269ebd0b51e0bd29ab/docs/ssa/ssa-v2/comparisons/stage-batch.md#a-sharp-threshold-on-the-standard-heap
[pins]: ../../../tests/ssa/cumulative/split-pins.tsv
[counts]: ../../../tests/ssa/cumulative/split-inventories.tsv
[tests]: ../../../tests/ssa/cumulative/README.md#split-edition
[frozen]: ../../../tests/ssa/cumulative/README.md#frozen-editions-through-4e6bef02
[limits]: ../../../tests/ssa/cumulative/README.md#reading-the-results
[split]: ../../../tests/ssa/split-transitions/owners.tsv
[operators]: krishnaswami-split-transitions.md#how-does-the-checker-compare-unions
[owners]: ../../../tests/ssa/cumulative/MergeOwners.lean
[replay]: ../../../tests/ssa/split-transitions/Replay.lean
[earlier-owners]: ../../../tests/ssa/cumulative/README.md#which-copy-of-a-generated-equation-does-a-proof-use
