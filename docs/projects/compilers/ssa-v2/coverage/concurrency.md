# Concurrent λ_lab — which observations and hypotheses matter?

**[Neel Krishnaswami][notice]**, *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. This supplement reads
`notes/concurrent/{README,model,proofs-machine,proofs-safety,proofs-monad,proofs-pools,theorems,lean}.md`
together. It uses the numbered statements of §6 over earlier status
summaries. The [pinned Lean development][port] is Krishnaswami’s.
[ConcurrentAudit][api] contains new Silmaril proofs and counterexamples.
See the [source credits](../papers.md), [later corrections](../corrections.md)
and [concurrent index](../concurrent.md) for the other proofs.

The closed scheduler observes restricted results, possible divergence
and faults. Blocking contributes no result. An open pool also tests
which observer positions it covers, where it can diverge and whether
it can make infinitely many marked moves. Typed thread equality
compares continuations at the same node on admissible replies.
A derivation is a fourth, syntactic test. These distinctions change
the answers below.

## New results

Names in this section are relative to `SSA.ConcurrentAudit`.
The links give the full statements.

Passage | Result and boundary
---|---
M5, `proofs-machine` | [`Variant.total`, `no_nat_variant`][variant]. An inhale of the empty heap chooses any natural countdown. All runs of the loop terminate in every frame. **No** invariant for this body indexed by the usual order on ℕ contains the start and decreases at each return to the loop, even with partial body triples and an arbitrary exit post. This tests the need for more general well-founded orders.
§5.1 D9, P4/P8 | [`bind_order_iff`, `bind_order`, `Ordered.bind_fails`][ordered]. For the non-stopping order `Pool.Le`, the **source post alone is insufficient**. The right prefix can return an extra bit by inhaling the empty heap. The same continuation reads an absent cell only at that extra result. All trees are embedded base trees. Under the P3 machine assumptions, support and monotonicity, sequencing as stated requires exactly **safety of the right composite**. A common safe post for the prefixes suffices. This preserves typed congruence and makes no claim against raw observation inclusion.
A5, absorption | [`havoc_absorb_iff`, `havoc_idem`][havoc]. For determinate families P implying Q, doing both resets agrees along named frames with resetting Q alone **iff** ownership of some Q footprint implies ownership of some P footprint at the input. Assume equivariance, no invention, W1–2 and known family and part names. In particular idempotence needs no ownership for this observation. Failure of both first exhales gives no thread step. This gives neither a typing nor fault freedom. Compare the [three other ownership tests](../comparisons/heap-ownership.md).
§5.8, `lean` §4 item 19 | [`incompatible_start`, `nb_without_fit_iff`][stationary]. A stationary incompatible frame admits immediate return but no completion of an action node. Dropping initial fit from `NbAt` for such a node adds **exactly** compatibility with every frame. The unit part already fits every frame.
§5.8, G1–2 | [`Observations.guess_not_assoc`, `literal_not_assoc`][observations]. With minimal representatives, guessing an arbitrary free name or reporting a private name as a literal covered label can separate the two bracketings of the modified bind. [The variants][raw] use the original observation bind. For one repeated end, `feedback_dead` and `feedback_inf` recover the two mark bits separately. Returning to one position does not imply absence of movement.
§5.8, L3 | [`frame_refinement`, `ro_iff`, `nb_iff`, `det_separates`][frame]. W1 and a persistent invariant on the source suffice to frame named refinement when the frame names are known. For a movable tree test read-only and nonblocking at the owned part, still quantifying over fitted observers. One outcome there does **not** suffice for determinism. Krishnaswami’s take can block beside an occupied token. [`fixed_ro`, `fixed_nb`][stationary] recover the base tests, including the exit-name bound. For determinism use `Machine.psiDet_iff`.
§§5.8, 5.10, P9 | [`stationary_iff`, `fixed_agreement`, `pool_fixed`][stationary]. With supported trees, equivariance and no invention, named agreement gives equal outcomes at one state exactly when faults agree. W1 and persistence on both sides extend this to all frames. Open equivalence of embedded trees at **empty tokens** already gives framed agreement under W1 and equivariance of formulas, without a separate persistence premise. [Temporary release](../comparisons/parallel.md) refutes the reverse implication from fixed frames.
§5.10, `lean` §4 item 20 | [`Guess.ends_before`, `excludes_after`, `not_named`][guess]. One standard heap thread makes a fresh name and inhales cell 0. A quiet observer vacates 0 and occupies 1 without declaring it. Only the first order can put 1 in the literal outbox. The observer fails the required naming test at that start. This witnesses the failure of exchange for **unrestricted observers**, with no claim of a difference in closed restricted results.
§5.12, K3(i) | [`Witness.visible`, `hidden`, `restored`][witness]. Remove only the input part’s support bound from partial region validity. With a witness naming the owned heap, a new lock is fresh for that heap. Hide the witness and the weakened test can choose the cell’s name as the lock. The existential premise holds and its conclusion fails. The pinned `CValidReg.ex` gives the conclusion with the support bound restored.
§5.12, `lean` §4 items 12–14 | [`acquire_needs_obs`, `release_needs_obs`, `total_join_needs_obs`][obligation] invert **all** pinned derivations at an input satisfying the assertion. Total validity also forces the token for acquire and join, by testing level zero. Partial validity forgets the lockset. With just a whole lock, `roundTrip_partial` validates acquire–release at the unrestricted exit, although `roundTrip_not_typed` excludes every grade and mode in an inhabited environment.
§5.12, total release | [`Release.inhabited_input`, `valid`, `no_fit`, `not_typed`][release]. Release a held lock, then destroy a free lock with an impossible invariant. The parts compose without an obligation. The total safety test has no admissible continuation at destroy. **No** fitting pool contains any such input. This separates semantic validity from derivability on arbitrary parts. It gives no execution violating lock discipline.
T4(a,c), §6.3 | [`Fork.outer`, `serial_one`, `no_effect`, `no_inner`][fork]. On the standard heap, the literal fork–join and stoup-let terms derive the outer equation. The serial side has the unit effect. At the empty input the fresh join rules out all three predicates on the parallel side, including nonblocking. The inner equation is underivable.
T4(b), earlier generator proposal | [`Ends.typed`, `two_ends`, `det`, `not_det`, `not_keepsSeg`][ends]. With an equivariant local choice action, two forks agree at every fresh reply but differ at a known name. Counting literal first-segment ends breaks determinism transfer if fork and stop are admitted as generators. The pinned deterministic generator test excludes fork.

## How to compose the earlier results

The [model interface](../concurrent.md#adequacy) in §§5.1 and 5.13
lists obligations D1–13. The following decisions apply to the machine
instance. They also explain changes of status between the README,
`theorems` §§6.0, 6.5 and `lean` §§1, 5–7.

* **§§5.2–4, M0–3, M5, M7.** [Runs](../comparisons/actions.md) transport
  by permutation and avoid extra finite sets up to restriction. Bind
  propagates a reachable fault, composes exits under their binders and
  preserves possible divergence. Framed triples need the stated
  supports. [M1 freeness on sets][res] covers each response signature.
  For [ghost triples](../comparisons/resources.md) distinguish removal
  determinacy, observation functionality and availability for total
  inhale. I0 applies to ordinary primitives. I9 alone does not replace
  the action specifications or all equation premises. The [instance
  equations](../../ssa-morphism-cells.md#why-the-typing-premises-matter)
  constrain typed uses. They need not determine raw steps on unspecified
  inputs. M4, M6/M6′ and M8–12 in §6.2G compare the one-frame theory.
* **A1–6.** [Moving frames](../comparisons/parallel.md) distinguish
  persistence from locality, named bind and feedback from unrestricted
  tests, and deleting from inserting a step. The name-enumeration
  counterexamples use a different signature from the sketch. For A6
  serialize the unblocked local thread first in the two-thread outcome
  theorem. The [open fork laws](../concurrent.md#thread-laws) use a
  **total** local prefix. Moving divergent local code past a peer can
  change [coverage](../../../../../Silmaril/SSA/ThreadLaws/Nontermination/Thms.lean). See the [parallel supplement](parallel.md).
* **§§5.5–7, K1–8.** [Safety](../concurrent.md#safety) distinguishes
  return from stop and chosen splits from annotated transfers.
  Scheduler exits match up to restriction, even when literal ids differ.
  K3(f) needs progress for total embedding. K3(i) needs control of
  formula choices on erased trees. K5 uses W1, equivariance, supported
  posts and inhabited formulas. Resources can remain outside the
  main post. K6–7 give an enabled thread in an unfinished good total
  state. K8 excludes both blocking and divergence by decreasing stages,
  without fairness. [Progress alone](parallel.md) also works with the
  greatest relation and total clauses.
* **§§5.8–9, G1–6.** [The four early sequence conditions fail left
  unit](models.md#lab-assertions-monad). Use the [waiting and nominal
  models](../comparisons/traces.md#segments-and-typed-equality).
  `Machine.segFam_ex_iff`, `segFam_dead_iff`, `segFam_inf_iff` allow
  enlarging initial knowledge beyond the environment, tree, part and
  position. Recording marks and issued names gives both directions
  of `agreeNom_iff_segFam` with the common universe and support
  bounds. G5 uses monotone posts and lock precision where indicated.
  The release counterexample matters even for reflexivity.
  For `lean` §4 item 21, [free then bottom](../../../../../Silmaril/SSA/Krishnaswami/Thread/DetCounterDiv/Thms.lean)
  and bottom can both diverge in any fitting initial frame. Only
  the first can cover the state where the observer takes the token.
  With the finer tests `psiNb_of_psiRo` holds.
* **§5.10, P0–9.** [Run tokens and precise transfers](../comparisons/traces.md#pools)
  rule out the earlier absence test. D8 is a preorder on safe trees. P1 retains the extra part at
  return until collection and excludes stop. P2 synchronizes shared
  tables and marks. P3 needs goodness of the source. [Named traces][traces]
  handle infinite marked runs. Literal finite histories work, but
  prescribing every future fresh id can fail. P4 covers supported
  recursive holes including silent feedback. P5–6 use a still
  environment and compare closed outcomes. [Unbounded P7–8][bridge]
  transport all four open tests in both directions for typed equality
  and forward for refinement, under W1, persistence, equivariance of
  actions and formulas, and no invention. Finite cuts alone do not
  justify divergence. [P9](../concurrent.md#pools) goes both ways
  on safe embedded base trees at token-free inputs.
* **§§5.11–13, L1–4, T1–5.** A [region scopes child
  returns][thread]. This repairs the false raw fork–join law. The
  [mixed interpretation][outer] validates both equation flags, including
  the 15 typed thread-law cases, while restricting effect transfer
  to inner equations. [Havoc validity and derivability](../release.md#l1-and-the-two-havoc-rules)
  differ. [L3(d)](../../ssa-deterministic-rule.md) keeps both
  nonblocking premises and totality on the deterministic side.
  [Adequacy and T5](../concurrent.md#adequacy) cover the standard
  programs, both flags and possible divergence. A nonempty outcome
  set can coexist with a blocked path. This refutes the stronger
  `lean` §7 item 7(c)(xi) proposal.

## Limits

* **G4.** [Finality][res] bounds successful ends per position for a
  fixed environment. Waiting must respect the bound. There is no
  uniform countable bound over arbitrary environments. Some waiting
  segments are unrealizable. The [nominal coproduct](../../ssa-nominal-resumptions.md#the-corrected-coproduct)
  holds for a lawful complete Elgot base with final parameter
  coalgebras. The early frame operations fail left unit. No
  identification with the thread quotient follows. The
  unrestricted map to pool observations [fails on unsafe trees][rawpool].
  [Safe iteration](../concurrent.md#pools) needs restrictions for
  many-to-one uniformity.
* **§6.4.** [The converse of P6](../concurrent.md#adequacy) fails with
  the original closed observer. [Exact representation of typed contexts](../comparisons/contexts.md)
  is a stronger test than contextual soundness. General pool-invariant
  effects, an open order observing blocking with obligations, and
  completeness for a redesigned observer remain research questions.
  See separate results on [morphisms](../comparisons/implementations.md),
  [fairness](../concurrent.md#fairness) and [weak memory](../comparisons/ra.md).
* **§6.1 and `lean` §§2–3.** See the [structural rules](../comparisons/rules.md)
  for intrinsic shape, substitution and frame closure, and restricted
  generation. S10 uses joint induction. S14 distinguishes partial
  parallel composition from its obligation-carrying variant.
  [S8](../acceptance.md) holds with one total typing on the standard
  heap but fails in general. S9 and S12 ask which
  conservativity and erasure principles hold. This supplement leaves
  S2, S4, S7, primitive exchange, §§1.8–9 and S13 to the separate
  typing and effects comparisons. It does not certify every statement
  in the earlier notes or every proposed proof argument.

## Reproduce

```lean
import Silmaril.SSA.ConcurrentAudit.Thms

open SSA.ConcurrentAudit

#check bind_order_iff
#check pool_fixed
#check nb_without_fit_iff
#check Witness.restored
#print axioms Release.no_fit
#print axioms Fork.no_inner
#print axioms Ends.not_keepsSeg
```

Build the [clients][tests] and replay their dependency closure.

```sh
lake build --wfail +Silmaril.SSA.ConcurrentAudit.Tests
lake env leanchecker --fresh Silmaril.SSA.ConcurrentAudit.Tests
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[port]: ../../../../../Silmaril/SSA/Krishnaswami/Thms.lean
[api]: ../../../../../Silmaril/SSA/ConcurrentAudit/Thms.lean
[tests]: ../../../../../Silmaril/SSA/ConcurrentAudit/Tests.lean
[variant]: ../../../../../Silmaril/SSA/ConcurrentAudit/Variant/Thms.lean
[havoc]: ../../../../../Silmaril/SSA/ConcurrentAudit/Havoc/Thms.lean
[ordered]: ../../../../../Silmaril/SSA/ConcurrentAudit/Ordered/Thms.lean
[stationary]: ../../../../../Silmaril/SSA/ConcurrentAudit/Stationary/Thms.lean
[observations]: ../../../../../Silmaril/SSA/ConcurrentAudit/Observations/Thms.lean
[raw]: ../../../../../Silmaril/SSA/ConcurrentAudit/Observations/Defs.lean
[frame]: ../../../../../Silmaril/SSA/ConcurrentAudit/Frame/Thms.lean
[guess]: ../../../../../Silmaril/SSA/ConcurrentAudit/Guess/Thms.lean
[witness]: ../../../../../Silmaril/SSA/ConcurrentAudit/Witness/Thms.lean
[obligation]: ../../../../../Silmaril/SSA/ConcurrentAudit/Obligation/Thms.lean
[release]: ../../../../../Silmaril/SSA/ConcurrentAudit/Release/Thms.lean
[fork]: ../../../../../Silmaril/SSA/ConcurrentAudit/Fork/Thms.lean
[ends]: ../../../../../Silmaril/SSA/ConcurrentAudit/Ends/Thms.lean
[thread]: ../../../../../Silmaril/SSA/ThreadLaws/README.md
[res]: ../../ssa-resumption-model.md
[traces]: ../../../ssa-pool-traces.md
[bridge]: ../../../ssa-pool-bisim.md
[rawpool]: ../../ssa-pool-bisim.md
[outer]: ../../ssa-outer-soundness.md
