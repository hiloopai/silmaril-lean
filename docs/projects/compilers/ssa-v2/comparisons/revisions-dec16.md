# SSA-v2 at 97309f8 · safety, separation and erasure

[Neel Krishnaswami][notice] wrote *ssa-v2*, including the later
concurrent and release/acquire (RA) proofs. This comparison keeps the
[original library and 28-note checklist](../release.md) at `80df7ea`.
Source names below refer to **97309f8**. Links identify public Silmaril
versions and independent proofs. The [9ba67f0 import guide][port]
covers the new machine and frame results. The [revision check](#revision-check)
distinguishes those imports from the other source theorems. Similar
names across revisions can have different types.

| If you want to… | Start here |
| --- | --- |
| Weaken a base derivation or combine label equations | [The unchanged questions and new sufficient premises](#base-weakening-and-record-equations) |
| Use a separation assertion on a history heap | [The current-view interpretation, frame laws and limits](#ownership-at-a-view) |
| Reason about shared compare-and-swap | [The atomic machine and its safety clauses](#shared-atomic-operations) |
| Reuse a soundness proof, erase ghosts or compare programs | [Which concurrent judgment to use](#concurrent-typing-and-equations) |
| Reproduce the comparison | [Source revisions and advertised refs](#revision-check) |

## Base weakening and record equations

The three `lab-assertions` notes (calculus, theory and proof) and
`Ref/{Sound,Replace}.lean` have the same Git blobs at the original pin
and at every tip in the [ref check](#revision-check). Since `b387723`,
the only change in `Ref/` moves `Ren.swap` from `GhostComm` to
`Iter/Syntax`. Earlier revisions changed some supporting definitions,
including subtyping and the model's choice operation. Use the original
[123 base rules][der] to test claims about that pin.

| Question | Original base calculus | Later concurrent calculus |
| --- | --- | --- |
| Theory §1.3, S2 | Replacement needs a *return* witness fresh for the parameters. Adding a location can strengthen that exit even if the added location was fresh on entry. The [general claim fails](base-extra-action.md). The five-contract case remains open. | `CDerOn.subst`, `.wk` and `.wkG` transport all four marked judgments. Require consequence, equation consequence when fresh congruence is enabled, and substitution closure of enabled laws. This calculus has no base replacement rule. |
| Base §4.11, theory and proof §1.9 | Given equations of the same two labels, take the meet of their entry records. Or hide a witness absent from the labels and stoup. Endpoint typings and semantic equalities hold. **Both unrestricted derivations remain open.** | `CDer.eqMeet` and `.eqExLab` are **primitive inferences**, already present in the [earlier revised rules][revised]. The latter now uses ghost weakening. Soundness of these inferences cannot establish admissibility in `Ref.Der`. |
| Concurrent `hiding.md` §§1–2 | No change to the existential rule on entry assertions. | Hiding here concerns the observable effects of a group of threads using local locks. See [unit predicates](#effects-and-directional-refinement). |

### Choosing a base proof

The following Silmaril results use `Std.sig`, `Std.specs` (read,
write, allocate, free, scheduler choice), **no region axioms**,
`HeapTypicality.effects`, and an infinite type of names with decidable
equality. A weaker allocation post or an additional allocator changes
the question. The [S4 counterexample](base-insertion.md) even allows
both typings to be total in the changed system.

- **Check a derivation.** [Protected names](base-protected-names.md)
  admits nested replacement, both effect transfers and active read-only
  invariance. The new [record corollaries][protected] use this check
  separately on each premise. [Run the client](../release.md#from-weakening-to-record-equations).
- **Check a producer.** [Remove the caller and frame](base-producer-test.md).
  [One fresh-address comparison](base-isolated-cell.md) on escaping
  producers is equivalent to S2 for all four judgments. Its hypothesis
  is one ordinary total nonblocking typing. Its conclusion is an
  equation at a permissive exit. An incoming pointer can reveal the
  private address as well as a return value. It suffices to test the
  remaining uniformly visible and uniformly isolated cases.
- **If direct retyping fails**, try [exit restrictions](base-exit-guard.md),
  [fixed keys](isolated-allocation-keys.md), [staging observations](stage-isolated-observations.md)
  or [a safe ghost footprint or equivalent implementation](ghost-key-transfer.md).
  `Retain.no_target` excludes every stronger typing of one producer.
  `Retain.comparison` still derives its equation.
- **Bypass universal S2.** [Returning real heap programs][returns],
  [induction on label inferences][records], [witness-dependent intermediate
  labels][cuts], [independently proved loop equations][binary] and
  [reversible encodings of arguments][packets] give distinct sufficient
  cases. See the [premise table](../release.md#base-19-record-equations).
  [Minimal-heap tests][basis] exclude a general branch selector.
  [Scheduler choice][scheduler] defeats a proof by outcome equality alone.
  Neither result refutes a final record rule.

## Ownership at a view

Read `concurrent/ra/{logic,proofs}.md`, RA-N, H, G and Q.
Write `erase(q)` for the part with its history heap replaced by
its latest values. At view `V` the new interpretation of an SC
(sequentially consistent) assertion `P` requires **both**
`erase(q) ∈ P` and currency of `V` for the owned memory of `q`.

| Source theorem | What survives the change of machine |
| --- | --- |
| `RA/Assn` · `satR_star`, `CAssn.entails_iff_satR`, `upL_sub_unique_iff` | Splitting an erased heap lifts uniquely inside the given whole. Separating conjunction therefore commutes with the interpretation. Entailment is equivalent to inclusion at **every** view. Uniqueness of an owned subpart is reflected inside a current whole. Even a pure fact requires currency. |
| `mem_satR_pt`, `RA/Spec` · `Spec.Valid.rValid`, `specs_rValid` | Points-to owns one history with the specified last value. The reader dominates its last timestamp **and** published view. A valid SC specification transfers at a current part to an RA machine over it. All five standard specifications are instances. |
| `RA/Along` · `ARuns.erase`, `.lift`, `aExitsTo_iff`, `aCovers_iff`, `aDivAt_iff`, `aInfs_iff` | For a current owned part, SC code with no fault there and the `RKnown` bound on environment, tree, view, part and observer state, compare a changing RA frame with its erasure. Match erased exits, coverage, divergence at an observer state and infinite runs. |
| `RA/LawsAlong` · `agreeAt_of_agreeNom`, `along_commute` | Lift the six heap laws and separate-action exchange from SC. Exchange needs two enabled disjoint parts, name bounds and an equivariant result. The environment is named and starts with a fitting frame. |

For a **closed pool**, [`safeD_poolTripleV`][port] preserves the
initial history frame and gives a final main-thread view at least
as large as its initial view. It is current for the returned
main-thread part. It need not be current for every leftover resource.
The total version also requires the total SC scheduler triple.

The changing-frame result extends the [fixed-frame results at b387723][history]. A redundant
write can disappear from the erased observation while changing the
message history. Silmaril's [six raw-store counterexamples](ra.md#the-six-heap-equations-at-exact-stores)
and [moving-frame comparisons][moving] use that distinction.
For multiple live threads see [calibrated open pools][pools], for
locks [the two schedulers](../release.md#lock-claims-in-the-two-schedulers),
and for compression [the finite schedules](ra-f.md) and [closed programs](ra-programs.md).
These use different environment or observation hypotheses.

### Split a current history heap

This client of the [418a92e library](../../../ssa-krishnaswami-dec16.md)
proves the heap case of the separating-conjunction law. The two
predicates can be arbitrary. The forward implication splits **this
very memory** into parts with the required last values. The reverse
combines the currency facts about those parts.

```lean
module
import Silmaril.SSA.KrishnaswamiDec16.RA.Cur.Thms

open SSA SSA.RAV

namespace HistoryClient

def atView (V : RA.View ℕ) (P : Set (Heap ℕ)) : Set (Mem ℕ) :=
  {m | erase m ∈ P ∧ Cur V m}

theorem separate (V : RA.View ℕ) (P Q : Set (Heap ℕ)) :
    atView V (SepAlg.star P Q) = SepAlg.star (atView V P) (atView V Q) := by
  ext m
  constructor
  · rintro ⟨⟨h, f, hp, fq, split⟩, current⟩
    obtain ⟨p, q, j, rfl, rfl⟩ := erase_split split
    obtain ⟨cp, cq⟩ := (cur_join j).mp current
    exact ⟨p, q, ⟨hp, cp⟩, ⟨fq, cq⟩, j⟩
  · rintro ⟨p, q, ⟨hp, cp⟩, ⟨fq, cq⟩, j⟩
    exact ⟨⟨erase p, erase q, hp, fq, erase_join j⟩, (cur_join j).mpr ⟨cp, cq⟩⟩

#print axioms separate
end HistoryClient
```

Save as `History.lean`. From the public repository root run

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiDec16.RA.Cur.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true History.lean
```

## Shared atomic operations

`concurrent/ra/step2.md` surveys possible extensions.
`ra/cas.md` §§1–5 narrows the first implementation to atomic
allocation, compare-and-swap (CAS), exchange and unsharing.
Compare the [older raw CAS action](ra.md) and Silmaril's
[private CAS simulation][private-cas].

- **Machine.** `RA/Atomic/{Act,Hist,Chain}` proves locality,
  equivariance, no name invention and absence of blocking for enabled
  actions. `restrict_incl` recovers the old machine. On consecutive
  histories a successful CAS updates the latest message. A mismatch
  can observe an older readable message. `no_lost_update` says that
  two successive successes at the same key with the same expected
  value require the first to have written that value back.
- **Ownership.** `Atomic/Cell` splits a fractional token only when
  the protocol family and initial timestamp agree. A full share
  excludes a second token. `Atomic/Clauses` defines `ASafe` using
  a supplied formula interpretation and protocol application.
  `aSafe_cas_iff` requires handling possible mismatches and, on a
  match, redistributing the old value's resource to establish the new
  value's invariant at the advanced view.
- **Limit.** `Atomic/Safe` proves composition and framing for
  `RSafeX`. Framing a view-dependent assertion uses view growth and
  monotonicity. The four node equivalences unfold a safety predicate.
  The native scheduler invariant, adequacy of the shared protocol and
  the lock and counter programs in `ra/cas.md` §§4–7 are outside these
  Lean results. A proof for an exclusively owned, current location
  cannot justify access by multiple owners.

## Concurrent typing and equations

### One soundness induction

In `concurrent/safety.md` §§1–4, a `SafeRel` interprets holdings as
owned parts and records which names are known. `Safety` supplies
sequencing, framing, loop and node laws. `Safety.Moded` also supplies
a way to forget totality. In `Conc/Sound`, read the conclusion of
`CDerOn.soundIn` by judgment.

| Judgment | Conclusion in `CJudg.SemIn` |
| --- | --- |
| Region or label typing | Safety in the supplied relation and the specified semantic effect. |
| Region or label equation | Equality in the selected interpretation **if** safety in the supplied relation implies SC safety (`ToSC`). |

The induction uses equivariance, no invention, W1, local actions,
valid specifications and effect generators. For enabled rules supply
the corresponding laws, determinism and loop uniformity, and
read-only invariance in both modes. Inner transfer of effects also
needs `KeepsEff` and `ToSC`. `scSafety` supplies both modes and
`semIn_sc` recovers SC soundness. The non-atomic RA theorem
`sound_ra` still goes through SC. For equations it gives partial validity of both
endpoints. Equality of observations uses a separate adequacy theorem
(`RA/Adequacy`, RA-E). A new atomic model would have to supply
its own laws.

### Ghost variables and erasure

In `concurrent/{syntax,ghost}.md`, a marking `Comp` selects the
variables permitted in computational operands. Assertions and effects
use the whole context. Observation binds a ghost. Compare the
[explicit separation premise in the original library][exec].
There are two erasures with different conclusions.

- `CTm.er` is total into `ETm`, including threads and locks.
  It commutes with renaming, value substitution and substitution for
  the stoup. For a nonfaulting source, `CTm.out_er_of_not_faults`
  and `CTm.outR_er_of_not_faults` preserve scheduler outcomes and
  exclude faults in the erased program. Ghost steps must stutter
  without introducing names and have a successor when enabled.
  On RA they also preserve the view. Here **ghost code** is erased.
  `outR` keeps the memory. The stronger
  [exit lemmas][port] also match the main view up to renaming.
- `CTm.erase` into λ_lab can fail on thread formers.
  Given a typing and a successful erasure, `CDerOn.erase_reg` and
  `.erase_lab` derive an equation with the re-embedded term. See
  `Conc/EraseEq` for the rule premises. Enable the generating rules and
  the partial counterparts of enabled total fix, fork and join.
  Exclude read-only invariance and both effect transfers. Region retyping may lower the mode and returns
  a grade bounded in the semantic effect order. For the earlier
  calculus use the [S7 table by direction](../../ssa-thread-s7.md).

### Effects and directional refinement

- **Unit predicates** (`hiding.md` §2, T4–5).
  `Pool.EquivS.unitP_iff` preserves the three new pool predicates.
  `NbU.out_nonempty` rules out an empty or faulting outcome set.
  `RoU.out_one` gives one outcome, which may be divergence.
  `DetU.out_eq` compares to a thread-free tree with a determinism
  certificate. The source leaves the singleton conclusion open.
  [Silmaril now derives it](#one-outcome-for-a-deterministic-unit).
  Silmaril [proves all three pinned T5 claims][effects] using the
  original effects, which exclude reachable thread nodes for
  determinism and read-only code.
- **Limits of hiding.** The half-lock example `Std.n1_not_eff`
  separates the original promises from the unit predicates.
  `Std.n3` exhibits an internal deadlock. Locality alone cannot
  imply nonblocking. The new reading is separate from the typing
  rules. General masking, composition of the new predicates and
  the proposed name bound need further arguments.
- **One-way comparison** (`equations.md` §4.11). Define
  `r ≤ s` by the equation `choice r s = s`. For valid regions
  `Conc/LePool` identifies this test in pool semantics with
  `PoolLeAt`. In segment semantics `Conc/LeTEq` gets `SegLeAt`.
  `Std.lockL_le_pool_not_teq` separates them. At the standard table
  `CLe.poolLeAt_std_inner` works for flag false. For flag true
  `CLe.poolLeAt_std` needs soundness of enabled outer determinism
  and unmeasured uniformity. The [corrected fork laws][fork] still
  have locality, totality and endpoint premises.

### One outcome for a deterministic unit

**New Silmaril proof of T5.** [`EffectResults.Unit.det_one`][one]
uses exactly the hypotheses of Krishnaswami's `DetU.out_eq`.
His comparison supplies a supported sequential tree with one
outcome in the chosen frame. `solo_one` tags its returns and uses
the earlier scheduler simulation to preserve that property.
Transfer the singleton set back by outcome equality. This last
step makes no claim that the original unit is thread-free, that
every schedule terminates, or that there are no blocked schedules.

Here the standard heap supplies equivariance, no invention and W1.
Start with no tokens, an empty stop post and known names covering
both the owned heap and its frame. The input is a semantic `DetU`
certificate. To obtain it from a derivation in the marked system
consult `Std/UnitPred`. The direct partial typing route
`CDerOn.unit_std` excludes both inner effect transfers.

```lean
module
import Silmaril.SSA.EffectResults.Unit.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.Fml.Thms

open SSA SSA.Nom SSA.SepAlg
open scoped Pointwise ProdAlg

example {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
    {D : Finset A} {h g w : Heap A} {c : (Std.thrD16 A).Tr X}
    (hd : Pool.DetU (Std.modelD16 A).Mt (Std.thrD16 A).sem
      (fun _ => ∅) D c (h, emp))
    (hh : supp h ⊆ D) (hg : supp g ⊆ D) (j : Join h g w) :
    ∃ o, (Std.modelD16 A).Mt.withSched.out (run (St.init (Tree.forget c))) w = some {o} :=
  EffectResults.Unit.det_one Std.mt_equivariantD16 Std.mt_noInventD16 Heap.w1 hd hh hg j

#print axioms SSA.EffectResults.Unit.det_one
```

Save as `One.lean`. Run

```sh
m=Silmaril.SSA.EffectResults.Unit.Thms
lake build --wfail +$m +Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms \
  +Silmaril.SSA.KrishnaswamiDec16.Std.Fml.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true One.lean
lake env leanchecker --fresh $m
```

### Transport across signatures

Read `signature.md` for the inventory, `signature-proposal.md`
for the design and `theorems.md` §6.6 for the claims.

| Claim at 97309f8 | Extent of the Lean result |
| --- | --- |
| X5, erased equations | `ESig.Hom.eqv` and `.veqv` transport equations. Preserve types of operations, the distinguished choice operation, location, thread and lock sorts, and images of erased axioms. `ETm.map_ssubst` maps terms under stoup substitution. Closure of the **equation relation** under that substitution is a separate question. |
| X0–4, annotated terms and models | `Ref.Model.val_map` treats values. `restrict` supplies the underlying sequential model with choice and location preserved. The full annotated derivation and pool comparisons are on paper. X3 is an instantiation once X2 holds. In the non-strict X1 argument, check that the allowed rules include the consequence and effect weakening it uses. |
| R1–2, `equations.md` §4.15 | Lifting an erased equation to a typed pool comparison (R1) needs a model validating the erased laws. The downward **observation** claim (R2) uses typed contextual adequacy followed by nonfaulting erasure on both sides. The source gives neither as a general Lean theorem. |

Silmaril's [sequential H1–H4](data-implementation.md) allow typed
implementations, with exact axiom images and safety in the reduct.
For interference see the [atomic implementation test][morphisms].
These compare different signatures and judgments from X0–5.

## Revision check

The compared default tip was advertised on 16 December 2026.
Counts are Markdown files under `notes/` and Lean topics under
`lean/SSA/`, excluding the aggregate. The [earlier changes](../corrections.md)
have their own source inventories.

| Source revision | Notes | Topics | Git tree of `lean/` |
| --- | ---: | ---: | --- |
| `80df7eaef18731316a51ccf036a32b6eb662b033` | 28 | 495 | `5f1180ec3dd48029f7b7350435f90ed3260acfcc` |
| `b38772309c535fd1b8fd0c80639f50b3617641aa` | 36 | 583 | `cb03061fba5df7825549afbbf3c5ae787220afcf` |
| `97309f8c929aee0ccab39a114e09bae142cdadc1` | 42 | 628 | `80a6d4d053f55f5a340982478d80ca0caec90b90` |

At the [public cutoff](../current.md#changes-since-the-historical-matrix),
[#12756](https://github.com/hiloopai/silmaril-lean/pull/12756) and
[#12758](https://github.com/hiloopai/silmaril-lean/pull/12758)
import selected topics from `9ba67f0f8893389fba9aa6efa79a30d9ad76d22f`.
The two subsequent source commits change 11 Lean files, all under
`Conc/`. The `RA/`, `Thread/` and `Tree/` sources are identical.
Use [that version's guide][port] for the public names and the
[notice][notice] for provenance. The note and topic counts above
measure the source trees.

The last `notes/` tree is `6670587dccaee87bb941db0489927e30c3ab961c`.
Since `b387723`, 81 commits change 187 paths in the net diff.
Six notes are new, all under `concurrent/` and discussed above.
Of the 18 edited notes only the fork plan is outside that directory.
In Lean, 46 topics are added and `Conc/Ex` is removed as the
structural proofs move to the safety interface.

**Other advertised refs.** The histories of `along-clauses`
(`1c2f3447`), `one-judgement` (`43993f82`), `pool-token`
(`43f9e306`) and the peeled `RA-basic` tag (`df9f51dc`) are
included in the default `master`. Only `pool-table` has a separate
commit, `1033c760d20fe6fe2449943555bf527dac49464e`. It tracks
running, detached and stopped entries, adjusts handle ownership and
removes the old join–join and detach-past refutations. The default
uses run tokens. The side commit changes 28 Lean paths and no notes. Removing a
refutation alone supplies no proof for the alternative table.

To repeat the object comparison in a source checkout with those commits,
run the following. The last command should print no paths.

```sh
r=97309f8c929aee0ccab39a114e09bae142cdadc1
git rev-parse "$r:lean" "$r:notes"
git diff --name-status b387723 "$r"
git rev-list 1033c760 1c2f3447 43993f82 43f9e306 df9f51dc --not "$r"
git diff --name-only 80df7ea "$r" -- lean/SSA/Ref/Sound.lean lean/SSA/Ref/Replace.lean \
  notes/lab-assertions.md notes/lab-assertions-theory.md notes/lab-assertions-proof.md
```

In the **unmodified source** at `97309f8`, Lean 4.34.0 built and
freshly replayed the aggregate. A transitive audit of 31,121 constants
in 629 modules, including the aggregate, found only `propext`,
`Classical.choice` and `Quot.sound`. The original build emits
deprecation and unused-variable warnings, so `--wfail` fails there.
To repeat the build and replay, run these in its `lean/` directory.

```sh
lake build +SSA
lake env leanchecker --fresh SSA
```

For **Silmaril** use the [warning-fatal import and axiom tests](../current.md#check-the-public-imports).
Those tests include both clients above and the
[record client](../release.md#from-weakening-to-record-equations).

[port]: ../../../ssa-krishnaswami-9ba.md
[one]: ../../../../../Silmaril/SSA/EffectResults/Unit/Thms.lean
[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[der]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[revised]: ../../../../../Silmaril/SSA/KrishnaswamiDec16/Conc/Rules/Thms.lean
[protected]: ../../../../../Silmaril/SSA/BaseRuleRepair/Protected/Thms.lean
[returns]: ../../../../../Silmaril/SSA/ReturningRecords/README.md
[records]: ../../../../../Silmaril/SSA/RecordDerivations/README.md
[cuts]: ../../../../../Silmaril/SSA/WitnessCuts/README.md
[binary]: ../../../../../Silmaril/SSA/WitnessCuts/Binary/README.md
[packets]: ../../../../../Silmaril/SSA/WitnessPackets/README.md
[basis]: ../../../../../Silmaril/SSA/RecordBasis/README.md
[scheduler]: ../../../../../Silmaril/SSA/ReturningRecords/README.md#why-exclude-scheduler-choice
[history]: ../corrections.md#history-frames-and-erased-results-at-b387723
[moving]: ../../../../../Silmaril/SSA/RAMovingFrame/README.md
[pools]: ../../../../../Silmaril/SSA/RAVPool/README.md
[private-cas]: ../../../ssa-ra-model-bridge.md#memory-resident-spin-locks
[exec]: ../../../ssa-exec-ghost.md
[effects]: ../../../ssa-effect-results.md
[fork]: ../../../ssa-krishnaswami-b387.md
[morphisms]: ../../../../../Silmaril/SSA/ConcurrentMorphisms/README.md
