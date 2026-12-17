# Soundness with safety, equality and effects on SC runs

[**Neel Krishnaswami**][credit] proves a joint induction in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15. At both equation flags, the
concrete equality compares five possible observations, including
deadlock. **The induction is proved. Several premises about arbitrary
semantic inputs remain open, and unrestricted total read-only
invariance is false.**

For a derivation in the published standard heap calculus, Silmaril
already proves [soundness with all rules](run-effect-sound.md).
[Get the exact `SemOrder` judgement](../current.md#getting-the-joint-conclusion-from-a-standard-derivation)
with three imports and no extra hypothesis. The proof uses the
segment interpretation inside the derivation. It need only handle
premises supplied by subderivations. This distinction matters for
both loop uniformity and read-only invariance.

This comparison covers `invariant-safety.md` §§7.10–7.12 at
`26b65f27`, the correction at `09a15d4c` and its proof through
`bef25974`. The
[public cutoff][cut] is separate. The links below select released
imports. See the [living ledger](../current.md) for later proofs.

## Which soundness theorem?

Import `Silmaril.SSA.KrishnaswamiSoundRuns.Thms` for the
[two SC and RA inductions](krishnaswami-sound-runs.md).

| Krishnaswami’s theorem | Meaning and use |
| --- | --- |
| [`CDerOn.sem_pool`](../krishnaswami-pool-orders.md) | Threadwise safety and segment effects. Inner equations use equality at a type. Outer equations use the pool order in both directions. |
| `CDerOn.soundInRuns` at `bef04c9a` | Use [`EqSemRuns` and `CJudg.ValidRuns`](krishnaswami-judg-runs.md). Partial safety is on runs. Transfer still needs preservation of segment predicates. Even [whole-lock cancellation](../krishnaswami-pool-laws-r.md) can change them. |
| `CDerOn.soundInOrder` at `91606423` | `ValidOrder` combines `SafeRuns` with `EffR`. Equations additionally compare denotations. At effect transfer, `InOrder` makes the receiver refine the donor. Lower closure gives the donor’s effect. The receiver supplies its own safety, including the original total triple in total mode. |
| `CDerOn.effR_eq_std` at `3e0e5895` (§7.10 L22) | Safety of typings and the effect clause, using [inner comparisons](krishnaswami-eq-false-order.md), `DetSeq` and `DetLoop`. Excludes `roInv`. The separate partial region bridge `effR_part_std` permits `roInv`, excludes both effect transfers and assumes neither deterministic closure. |

In the joint induction, `ToRuns` connects the chosen safety relation
to validity on runs. The non-atomic RA specialization
`sound_ra_order` excludes `roInv` in **both** modes. It uses RA
safety for typings and the supplied equality for equations.
[Physical RA triples, projections and CAS](../current.md#releaseacquire-and-cas)
have their own premises.

## The standard heap

`CDerOn.soundOrder_std` uses `EqSemRuns.pool` at both flags.
Equivariance, locality, no invention of names, W1, I0, valid
specifications and action effects hold in this model. The concrete
pool supplies `InOrder` and name-preserving `UnifN`. Here are the
six remaining arguments in the **source statement**.

| Argument | Decision at the public cutoff |
| --- | --- |
| `DetSeq` | **Proved by Silmaril.** [`RunEffects.DetSeq.standard`](../deterministic-sequencing.md) replays one path and transports a continuation along permutations. The intermediate return may hide a fresh address. |
| `DetLoop` | **Proved by Silmaril.** [`RunEffects.DetLoop.standard`](../deterministic-loops.md) gives one deterministic bound for the whole loop. Use a bound for a finite approximation if it has an exit. Otherwise free the owned heap and diverge, retaining the thread tokens. The proof allows fresh names on feedback. |
| `.law` → `SatOrder` | [Four groups of laws](#laws-and-the-discard-correction). Validity of both endpoints and all semantic typing premises is required. |
| `.det` → `DetSoundOrder` | Given `r ⊕ s = s`, recover `r = s` when `r` is partially valid and nonblocking and `s` is total, deterministic and nonblocking. [Reversal below a deterministic base tree](deterministic-pools.md) needs an exit or run totality of the upper tree. The [segment theorem](run-determinacy.md) has different premises. |
| `.fixUnif` → `Unif` | Open for general semantic squares at the standard heap. [The guarded rule](krishnaswami-fix-unif-runs.md) needs no external start premise. For a [derived square](ranked-derivations.md), no name guard is needed. |
| `.roInv` → total `RoInvAtR` | **False** even for a lockset-free invariant. [Krishnaswami’s G1, formalized by Silmaril](total-invariant-on-runs.md), separates the outer equation from the inner one. Partial SC invariance uses the lockset-free premise. |

For the direct proof, also import `Silmaril.SSA.RunEffects.DetLoop.Thms`.
Pass `SSA.RunEffects.DetSeq.standard` and `SSA.RunEffects.DetLoop.standard`
as the first two arguments to `SSA.Designated.SC.Std.CDerOn.soundOrder_std`.
Each of the last four is required only at flags enabling its rule.
The same `roInv` tag enables both modes. Limiting it
to partial SC, allowing outer effect transfer and changing the
whole-lock generator from `Fx.none` to `Fx.nbOnly` are **proposals**
in §7.12. No rule table or earlier theorem is retired.

Silmaril’s [additional rules](run-effect-rules.md) implement both
outer transfers and the whole-lock clause with checks on individual
applications. For total invariance, every first-segment end on a
subpart of an admitted input must return with the world unchanged.
For deterministic choice, locality of the upper region or exclusion
of autonomous divergence at every reachable observer state suffices.

## Laws and the discard correction

At `f281fc06`, `satOrder_std` asks for the following four groups.
Krishnaswami supplies eleven thread laws and the ordinary observation
equation. `AgreeAtAll.poolEqAtRuns` compares the first segments of
two complete regions with a common continuation. It needs agreement
of the prefixes along frames and validity of both regions. There is
no need to invert run validity of a sequence.

1. **Fork-join, fork-first and fork-past.** Silmaril has
   [all fourteen thread laws](run-cong-thread-laws.md). Moving local
   code retains its totality requirement. The older region interface
   uses a different effect clause in that premise. To instantiate
   `PoolForkLawsRuns`, check the fields with `ValidOrder`.
2. **Discard, duplicate and commute.** The
   [released first-segment laws](krishnaswami-law-runs.md) assume
   `RoSeg`. The new region goals use `RoR`, which permits a
   comparison with bottom.
3. **Heap axioms**, including write-write.
4. **Observe-discard.** Like write-write, the earlier proof uses a
   first step safe on the part alone. Run validity checks fitting
   starts. The gap in that argument does not refute either law.

**Why the first tree premise for discard fails.** At `3e4adae7`,
`PoolRoLawsTrees.discard` asks for `RoR` and no divergence in
the first segment. Krishnaswami’s correction uses a new lock with
empty resource, immediate destruction, then bottom. The first segment
ends at the lock node. The tree is equivalent to bottom, so it
satisfies `RoR`. Dropping it before a return adds a completed run.
This is a hand counterexample to a premise of the conditional theorem.

At `09a15d4c`, discard instead requires `∃ e, c ≤ ret e`. The
tree-to-region theorem `poolRoLawsOrder` now asks for `RoEndsTot`
as well as the three tree laws. At parts admitting a start,
`RoEndsTot` must obtain the return bound from the region’s total
typing and read-only effect. Where no start fits, the two comparisons
hold vacuously. Duplicate and commute still take all of `RoR`.

**The three corrected tree laws are proved** in Krishnaswami’s
source at `af4f7fae8de3cde1d5b65c66a659fa9fb9e8be50` (§7.10 L23).
The comparisons with a return and with bottom each reverse (E3).
`poolRoLawsTrees` uses equivariance, no invention, W1 and locality.
`poolRoLawsTrees_std` supplies exactly the corrected tree argument
of `satOrder_std_ofTrees`. **`RoEndsTot` remains a separate
premise.** The source theorem settles the tree question still listed
in the §4.15 plan at `bef25974`.

## Deterministic witnesses

Section 7.11 retains `DetR`. At each input part it asks for a
deterministic base tree above the program, with a finite set of extra
names. The [sequencing](../deterministic-sequencing.md) and
[feedback](../deterministic-loops.md) proofs on the heap leave the
following questions about more general machines.

- **D1 and D6 are hand arguments.** A thread saves fresh lock names
  after destroying the locks, then uses them in a stamping action.
  D1 needs one extra name. Its literal no-op on a missing cell
  violates frame preservation. Give the empty part a frame with
  a zero cell. With a distinct stamp name the action changes that
  frame to one. D6 specifies a fault on a missing cell and proposes
  a loop needing unboundedly many names to release successive
  fractions of a resource. Both need a simulation that allows the
  continuation to use the destroyed lock’s name. The existing
  cancellation law has a fixed continuation.
- **D2–D4 concern alternative definitions.** Disjunction and hiding
  can give different witnesses at different parts. A unique return
  alone says nothing about visible thread resources. Recording the
  entire path can destroy determinacy. A flip followed by unit has
  two paths to the same value.
- **D5 and D7 propose sufficient hypotheses.** Under Hn′ a reply
  determines the next state, and fixing the input names and reply
  fixes each name of the reply and next state. Hν supplies a fresh
  name without changing the state. The proposed general proofs of
  sequencing, elimination of extra names and feedback are unfinished.
  The heap replay proof has its own explicit step hypotheses.

## The nine rows of §4.15

| Rows | Released results |
| --- | --- |
| 1–4 | Krishnaswami’s [bind and nodes](run-cong-bind.md), [loops including infinite runs](krishnaswami-loop-runs.md), [frame](frame-8126df13.md) and [concrete interface](run-cong-interface.md). Silmaril’s [one-round test](iteration-on-runs.md) dispenses with growth of the invariant. |
| 5 | [Tree uniformity](krishnaswami-unif-runs.md) and [typed pure maps](krishnaswami-fix-unif-runs.md). The forward tree comparison checks preservation of known names. For semantic squares see the [recurring exposure condition](observer-contact.md). |
| 6–7 | Silmaril proves [substitution into typed semantic holes](run-cong-holed.md) and [closed outcome comparison](run-cong-closed.md). [`RunContexts.regionEq`](run-contexts.md) carries a pool equation to all run-typed closing tests. Possible blocking needs I0 in general. At a specified reservation check that a start fits. Representation of [arbitrary syntactic contexts](contexts.md) is a separate question. |
| 8–9 | [Choice and first-segment agreement](run-cong-choice.md), the [thread laws](run-cong-thread-laws.md) and [Krishnaswami’s fork swap with any stop post](krishnaswami-fork-runs.md). See the four groups above for the precise law-satisfaction problem. |

## Source pins and imports

The [previous nine-row comparison](runs-5681a2c5.md) ends at
`94785256`. Of the 45 Markdown notes only `concurrent/refinement`,
`concurrent/invariant-safety` and `concurrent/lean` changed since
then. The [base §1.9 equations](../current.md#remaining-proof-questions)
and the [RA and CAS claims](../current.md#releaseacquire-and-cas)
are unchanged. Counting the root, `SSA` reaches all 844 source Lean
modules at `26b65f27`, 846 at `09a15d4c` and 850 at `bef25974`.
The last revision has the same Lean tree as `af4f7fae`.

| Revision | Lean tree | Notes tree |
| --- | --- | --- |
| `26b65f27bbb41acd9277548fd81c824699bcaaa2` | `54125fa415efddd272c1596c302b88f1e2c19a9d` | `36f74436e4bfdb2c4d055c1038ddcada149fc9a6` |
| `09a15d4ccecb905ab16935211bb858940ddeeda6` | `35e7dfe4be68d504a53e8c4c0b0b0709cf3b3c3d` | `990a2c61c16b3fd3a03da19e8b3cecad2a939a19` |
| `bef25974ce89a5123aee1447c4e3eadfb9337926` | `c12c0fba2cb31b90f417b62923528c43ceef85cd` | `f0be1b6219f774e0d18c535b4994bea4d5901234` |

At the [public cutoff][cut], the law assembly, the two L22 modules
and L23 are **source results**. Import
`Silmaril.SSA.KrishnaswamiPermRuns.Thms` for all 48 names in
[`SC/Thread/EffRSmul`](krishnaswami-perm-runs.md).
Silmaril’s [independent `LeRet.perm_iff`](run-equivariance.md)
needs machine and formula equivariance. Krishnaswami’s `LeR.smul`
also allows a change of stop post by inclusion.

Of the other pushed branches, `m4` at
`20e1bb9011728bdbc1096cab26af3b044b477191` has three commits
outside the history of `bef25974`. All three proof files it adds
(`SafetyInstRuns`, `SoundEqRuns` and `SoundPoolRuns`) are byte-for-byte
identical at the two tips. [`pool-table`](revisions-dec16.md) retains
one alternative scheduler commit. The other three branch tips and
the `RA-basic` tag are ancestors of `bef25974`.

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[cut]: https://github.com/hiloopai/silmaril-lean/commit/c2f82169df7698e362b053626524652381169faa
