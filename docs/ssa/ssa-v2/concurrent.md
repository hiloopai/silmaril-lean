# Concurrent λ_lab

For later proofs and changes to the open items below, see
[**current coverage**](current.md).

Neel Krishnaswami designates the concurrent notes (`concurrent/README.md`) as the current
specification. Use the numbered statements in §6 (`concurrent/theorems.md`) and the actual
hypotheses in Lean when the overview tables in the notes disagree.
The thread design (`lab-assertions-threads.md`), monad design (`lab-assertions-monad.md`), fork decisions (`lab-assertions-fork.md`)
and formalization guide (`concurrent/lean.md`) explain the changes. Numbers below are
from the concurrent notes. See the [status key](README.md#reading-the-checklists).

## Judgements

Syntax §§1–3 (`concurrent/syntax.md`) and syntactic proofs (`concurrent/proofs-syntax.md`).
The target needs the language of terms, the derivability relation and
a separate interpretation of that relation.

- [x] §§1–2. [Common language, E1–E7 and F1–F9](comparisons/rules.md#common-language-and-assumptions).
  Logical witnesses have signature types. Entailment and effect
  order are semantic premises (§3.13). With unconditional
  predicate weakening, `inhale_not_le_one` refutes F9 at
  bottom. The later repair tests satisfiability.
- [x] §§3.1–3.10. [Typing](comparisons/rules.md#threaded-judgements).
  Label entry is contravariant. Jump includes the exit effect.
  Total inhale requires availability even off the precondition.
  The two compound total refill rules belong to the base calculus.
- [x] §§3.11–3.12. Fork transfers precise ownership. Total join
  and acquires test the level against the thread and all
  obligations. Join transfers resources and returns no value.
  **Negative** `equivalent_bodies` separates formula identity
  in handles and lock shares from equivalence of their assertions.
- [x] (S1) Intrinsic shape, `LTm.emb`, `CTm.erase`, `CTm.erase_emb`
  and strengthening. [Silmaril’s syntactic criterion](../guides/ssa-concurrent-syntax.md)
  `erasable_iff` excludes thread nodes and live ghost variables.
  `erase_ssubst` requires success on both inputs.
- [x] (S2–S3, S5) Renaming and weakening follow from
  `CDer.subst` with substitution closure. `cDer_iff_noFrame`
  needs frame closure. `Std.MetaAx` discharges both.
- [x] (S4) [Stoup substitution](../guides/ssa-refined-concurrent.md).
  `subst_region`, `subst_label`, `subst_eq_region` and
  `subst_eq_label` allow `ro-inv` in the body when the old
  exit domains entail its invariant. Require substitution-closed
  laws, the indicated modes and the typing witnesses for equations.
  `valid_region` and `valid_label` give semantic substitution
  without the invariant test.
- [x] (S4) **Negative** `stoup_fails` and `label_stoup_fails`
  use a valid weakened specification of read. Two successive
  reads exceed the derivable bound of one at a single cell.
  Even the substituted reflexive equation is underivable.
- [x] (S4) **Negative** [Standard read](../../../Silmaril/SSA/StoupRead/README.md).
  `Standard.failures` uses the actual standard specifications, effects
  and heap axioms. Both inputs have total typings. An observation of
  a zero cell at some unspecified location lets `roInv` recover a
  *named* cell. Substituting a read of that cell forces the continuation
  to work at every location in the observation fiber. Neither the
  region nor its abstraction then has the required typing, even
  allowing a different effect.
- [x] (S4) [Read paths](../../../Silmaril/SSA/StoupRead/Path/Thms.lean).
  In `Silmaril.SSA.StoupRead`, `subst_region`, `subst_label`,
  `subst_eq_region` and `subst_eq_label` recover syntactic substitution
  along standard reads ending in a jump, with the exit grade bound.
- [x] (S6) Krishnaswami’s `cDerOn_iff_gen` characterizes typing
  judgments when all generating rules are admitted and `roInv`
  and both equality-based effect rules are excluded.
- [x] (S6) [Leaf inversion](comparisons/rules.md#threaded-judgements)
  covers all formers. Fresh binders and stoup lets retain
  the disjunction/existential tree. Even without the rule
  exclusions one inhabited input forces global precision
  for fork and newlock and the transfer condition in total mode.
- [x] (S7) [β contractions](comparisons/rules.md#typing-preservation)
  use the S6 restrictions. Stoup and fix also need closure
  under substitution. Fix gives partial mode. Arrow β needs
  `WkBound` and may change the effect while retaining
  predicates. The standard table supplies both bounds.
- [x] (S7) For η, zero needs no typing premise, top contracts
  and label products expand. Arrow contracts off bottom.
  Expansion needs a representing effect. The [later proof](corrections.md#after-the-pin)
  at bottom uses F9 and admission of all label formers.
- [x] (S7) [Additional typings](../guides/ssa-concurrent-syntax.md).
  `product_eta` contracts **label** product η in either mode.
  `arrow_eta` and `arrow_expand` cover a partial arrow in both
  directions with `NoRoInv` on the input. The output derivations
  can use effect transfer.
- [x] (S7) [Pinned rewriting](../../../Silmaril/SSA/Krishnaswami/Std/MetaRewrite/Thms.lean).
  `Std.rewrite_typing` uses generator congruence, equality in
  **every** environment and `NoEqEffect`. Forward `Std.prod_eta`
  also excludes `roInv`. See `CTm.Sim`, `CDerOn.sim` and
  `CDerOn.newlock_precise` in the declaration index.
- [x] (S7) **Negative** `local_rewrite_fails`,
  `product_expansion_fails`, `sum_expansion_fails` and
  `sum_contraction_fails` distinguish the typings for **values**
  on the pinned rules.
  [Decision 41](corrections.md#preconditions-and-typing) changes the
  premises that made the examples work.
  See [Krishnaswami’s later η proofs](corrections.md#rewriting-under-the-precondition)
  with the restrictions on inhale and the effect rules.
- [x] (S7) `MetaLawLeft` contracts observation, discard-new and
  available cancellation. `MetaLawWeaken` covers both
  directions of exhale weakening. `MetaComm` and
  `MetaCommExhale` prefix the exchanged generators to
  the old bound. Keep total availability, determinate removal,
  rule admission and `LeEnv` where required.
  **Negative** `not_inhale_jump_fresh` refutes forward typing
  for new-inhale. `fork_join_expansion_fails` separates one
  direction for a transferred cell. `new_new`, `new_action`,
  `new_observe`, `fix_natural` and `fix_diagonal` give
  both typings from a common body or compatible invariants.
- [ ] **Obligation** For S7 beyond these sufficient premises,
  test arbitrary endpoint typings and exact effect preservation
  by direction, including thread laws.
- [x] (S8) Beyond single `LAx` steps, `lift_basic` lifts equations
  without pure uniformity, given a closed invariant respected by
  endpoint actions. `lift_full` uses an extended rule system.
  [An alternative](../guides/ssa-conservativity.md) `Conway.cder` uses
  unrestricted input and exits and `FreePre` on specifications.
  `Conway.framed_reg` and `framed_lab` admit dependent refinements
  when the input supplies a common frame sufficient at every exit.
- [x] (S8) **Negative** [Independence of pure uniformity](../guides/ssa-conservativity.md#why-pure-uniformity-cannot-be-derived-in-general).
  `Uniformity.equal_lab` equates a one-entry loop with a
  two-entry loop whose second entry is dead. Both have the same
  partial typing. In a model with a singleton state and location
  value, `Uniformity.separate` rules out every pinned inner
  derivation for any effect algebra. The separating marker tests
  derivability. It is absent from the actual machine outcomes.
  `Uniformity.sequential` gives a proof using base simulation.
  `Uniformity.equation_iff` characterizes inner derivability
  of this example by impossibility of the input assertion.
  `extension_iff` permits the equation also when the extra
  uniformity rule is enabled.
- [x] (S8) [Restrictive exits](../guides/ssa-restrictive-exits.md).
  For `BasicEq` (all λ_lab rules except pure uniformity),
  `lift_without_inv` uses one endpoint typing omitting `roInv`.
  `lift_std` permits it if that typing omits equality-based effects.
  `lift_unchanged` also permits those effects when every action of
  the typed endpoint preserves the input. These give a derivation
  at either flag with the original exit refinements.
- [x] (S8) **Negative** [Two full typings](../guides/ssa-restrictive-exits.md#counterexample-to-two-sided-lifting).
  `Cell.peek_not_admitted` defeats a sufficient test for an
  imprecise specification, but `Cell.peek_beta` still proves
  the equation. The stronger result is `Witness.not_lifting`.
  One stoup β under a deterministic read gives `BasicEq` and
  identical denotation trees. Both regions have the same partial
  typing and unit effect without equality-based effect transfer.
  Both require `roInv`. Widening the exit gives `wide_eq`.
- [x] At the restrictive exit `separate_inner` excludes the inner
  equation for every thread model over this machine, with no region
  axioms. `separate` excludes both flags in a model with inhabited
  formulas but no equivariant formula family over an inhabited
  context. `separate_det` also permits the determinism rule.
  These are failures of derivability. See the
  [public client](checks.md#testing-two-sided-lifting).
- [x] (S8) **Standard heap** [Full lifting without pure uniformity](../guides/ssa-allocating-exits.md).
  `Allocating.lift_heap` uses just **one** full endpoint typing.
  Both endpoints may allocate. With the original standard
  contracts, axioms and effects, allow loops, restrictive
  exits, `roInv`, effect transfer and either equation flag.
  `rewrite_heap` and `rewrite_heap_lab` recover a partial
  typing of the other endpoint. This establishes the equation,
  without promising preservation of a total typing.
- [x] (S8) **Negative even for two total typings**
  [One read and stoup β](../guides/ssa-total-exits.md).
  One program jumps directly and the other first binds
  the same exit. `Total.same_tree` compares the denotations.
  `both_total` gives the two total typings at unit grade
  and a tight exit. `not_lifting_basic` refutes lifting
  without loops or pure uniformity. `separate` excludes
  derivations at either flag for every effect algebra on
  the witness thread model. `separate_det` admits even
  the determinism rule. `wide_eq` changes only the exit.
  `separate_lab` gives the failure for labels.
- [x] **Scope** This model has uncountably many resource
  atoms, a singleton location sort, a valid imprecise read
  post and no region axioms. `both_iff` characterizes
  existence of the total typings by the read-only promise
  with both transfer rules disabled. With transfer enabled,
  either typing still needs `roInv`. The example leaves
  [standard sequential lifting](assertions.md#refinement)
  and the standard threaded `BasicEq` theorem above intact.
- [x] (S8) [Standard heap and full equality](../guides/ssa-uniform-exits.md).
  `Uniform.heap_reg` recovers a partial typing from either
  endpoint typing. `heap_lab` resets entry promises.
  `heap_iff` reduces the two-sided region equation at either
  flag to one label loop rule. `heap_measured` derives it
  with a decreasing variant and a basic commuting square.
  `Stages.joined` uses the rewrite under join.
  `Scheduler.no_variant` excludes the variant for an
  inhabited scheduler cycle even after a body rewrite.
- [x] (S8) **Negative** [The actual standard threaded heap](https://github.com/hiloopai/silmaril-lean/blob/a5729ba7b7bf7594369861f6b41c05b30d21d247/docs/projects/compilers/ssa-heap-cycles.md).
  Adding one unused block to a scheduler cycle preserves
  λ_lab equality and common-grade partial typings, even at
  emp. `Cycles.equation_iff_empty` admits the inner equation
  exactly at an unsatisfiable input. `not_regionS8` and
  `not_loopS8` refute both principles at flag `false`.
  The proof covers all inner detours, including effect transfer.
- [ ] **Conjecture** Test the standard outer flag separately.
  `cancel_lock_iff` breaks the separating invariant using a
  derivable outer lock equation. `padded_no_total` also
  leaves the case of two standard total typings separate.
- [x] (S9) **Negative** `Choice.nonconservative` uses two
  interpretations of a pure choice symbol. No custom region axiom
  is required. `reflect_region` and `reflect_label` exclude
  `eqEx`, `eqBot`, `rewrite`, `fixUnique` and `law`.
- [x] (S12) `Removes.erasure` gives a refined equation for typed
  cancellation paths. For a matched inhale/exhale then return,
  `probe_iff` characterizes the equation by availability on
  every heap under the stated determinacy and typing hypotheses.
  `blocked_not_equal` separates the terms despite successful
  syntactic erasure. See [the closed operational results](corrections.md#fork-preconditions-and-choice)
  for executable graphs and separated terms.
  (S11) is (T4).
- [x] (S10, S13, S14) [Rule indices](comparisons/rules.md#check-the-public-api)
  cover all 116 threaded and 123 base constructors.
  `CDerOn` restricts a single positive family. Eliminating
  sequencing needs sub-effect and, for effect transfer,
  equation regrading. Derived `spawn` has an empty result
  formula. `par` is partial. `parObs` keeps the obligation
  token with a level bound.

## Safety

Model §§5.1–5.7 (`concurrent/model.md`) and safety proofs (`concurrent/proofs-safety.md`). For (M0–M12),
including (M6′), and (A1–A6) see [executions](assertions.md#executions),
[ghosts](assertions.md#ghosts) and [parallel execution](assertions.md#parallel).
(M4, M6, M8–M12) are comparisons with the one-frame theory.

- [x] (K1) Tokens, partial joins, cancellation, obligations, support and
  (W1) for parts. [Ownership comparison](comparisons/traces.md#safety).
  W1 on the base lifts to both parts. The [process CSL](integration.md#separation-logic)
  invariant alone supplies neither lock shares nor wait levels.
- [x] (K2) [Scheduler and pool](../../../Silmaril/SSA/Krishnaswami/Thread/Pool/Thms.lean).
  Under equivariance, `exitsTo_run_iff`, `faults_run_iff`,
  `blocked_run_iff` and `diverges_run_iff` match the four
  possibilities separately. Exit comparison uses nominal restriction.
  In the [unused-lock example and standard-heap client](../guides/ssa-pool-names.md),
  the scheduler can return a bound name already in the lock table.
  The pool returns a different name with the same restricted outcome
  and final state. For this one-allocation thread, literal agreement
  holds exactly when the state's support contains the lock domain.
  Two allocations can separate literal exits even from an empty
  table. The nominal comparison needs no I8.
- [x] (K3a–e,g) Safety under return, bind, frame, consequence and
  invariant/variant loops. Total implies partial. Partial safety
  uses the greatest relation, total safety the least. Erasure
  forgets the annotated choice of split.
- [x] (K3f,h,i) [Total tree embedding and hidden names](../guides/ssa-closed-pool-safety.md).
  `triple_embed_total` covers supported base trees with local
  actions. `partial_smul` and `total_smul` cover equivariant
  machines and formulas with invariant levels. The forgetting
  theorems require that no formula use a hidden name outside
  the retained set, support bounds and name-independent posts.
- [x] (K3h,i) **Negative** `bareLock_counterexample` refutes
  unrestricted forgetting for erased trees. With atoms as formulas
  and none known, there is no supported formula to choose.
- [x] [Sharper transfer criteria](../../../Silmaril/SSA/SafeTransfer/README.md).
  Given base safety, `Safe.safeTot_iff` characterizes total
  embedding by framed progress. `SafeTO.smul_iff` transports
  levels along the permutation. `SafeTO.forget_names` accepts
  a sufficient test on formula choices at fork and newlock.
  `forget_total_false` refutes unrestricted forgetting even
  with a name-free formula available.
- [x] (K4) Pinned [partial](../../../Silmaril/SSA/Krishnaswami/Thread/SafeDLaws/Thms.lean)
  and [total](../../../Silmaril/SSA/Krishnaswami/Thread/SafeDTotLaws/Thms.lean)
  rules for supported, annotated trees. In `SSA.Machine` append
  `fork`, `join`, `detach`, `newlock`, `acquire`, `release` or
  `destroy` to `safeD_` or `safeDTot_`. Fork and newlock take precise
  inputs. Detach requires only empty parts in the child's post.
  Destroy needs the full unheld cell. In total mode the transferred
  parts at fork, newlock and release have no held cell. Join and
  acquire check the level before waiting.
- [x] (K5) [World preservation](../../../Silmaril/SSA/Krishnaswami/Thread/World/Thms.lean).
  `GoodAt.step_safe` and `GoodPool.run_safe` use the staged safety
  clauses and (W1). With equivariance, inhabited formulas, a
  supported post and initial safety, `Machine.run_triple` gives
  a framed triple. `Machine.plus` allows resources outside the
  main postcondition to remain at exit.
- [x] (K6–K7) [Progress](../../../Silmaril/SSA/Krishnaswami/Thread/Total/Thms.lean).
  In a good total state `GoodAt.waits` gives an awaited level
  strictly below the disabled live thread's level and every obligation
  it holds. `GoodAt.enabled_nonempty` applies until the pool is done.
- [x] (K8) `GoodPool.run_total` uses well-founded stages,
  equivariance and (W1) to exclude both divergence and blocking
  in every compatible frame. A continuing turn decreases the
  multiset of ranks, even when a fork increases the thread count.
  `Machine.run_tripleTotal` starts with empty tokens and obligations
  and the total return post. It needs no fairness premise.

## Segments

Model §§5.8–5.9 and monad proofs (`concurrent/proofs-monad.md`). Preserve exits, divergence at
a position, positions covered and infinite interaction with the environment.
Combining the three non-exit observations can invalidate nonblocking.

- [x] (G1–G2) Plain and nominal segments, waiting, monotone bind,
  iteration and the four complete Elgot laws. [The admissible maps](comparisons/traces.md#segments-and-typed-equality)
  are arbitrary on plain segments. For nominal segments one
  finite support must work in both input and position.
  `dagger_strength` carries parameters through feedback.
  Codiagonal needs preservation of the divergence label
  at motionless inner feedback.
- [x] (G3) `Machine.seg`, `agreeNom_iff_segFam` and `refNom_iff_le`.
  Use fitting environments with names and keep the size hypothesis in
  the reverse comparison.
- [x] (G4) First-segment bisimulation, uniformity, quotient of supported
  trees, `toRes`, `resLift`, `bisim_iff_segFam_cutCls` and `Bisim.tEq`.
  `factors_toRes_iff` gives unique factorization through
  the quotient. A nominal coproduct would require more.
- [x] (G4) [Bounded finality](../guides/ssa-resumption-model.md).
  `exists_image` identifies the quotient with the image of tree
  denotations for a small separating family of tests.
  `segment_final` uses actual segments for a single named
  environment and bounds successful ends per position.
  **Negative** `no_unbounded_final` gives the powerset
  obstruction. `no_uniform_wait_bound` rules out one waiting
  bound for every environment. A single environment need not
  separate all the classes.
- [x] (G4) New [interpretations in Silmaril](../guides/ssa-pool-bisim.md).
  At a fixed type `PoolBisim.safeResToPool_surjective` and
  `safeResToPool_eq_iff` map classes with a safe representative
  onto the typed pool quotient. With `LocalEnabled`,
  `resToPool_surjective` works on all finitely supported trees.
  `resObservations_toRes` computes all four observations at a
  fitting start. The computation rules for bind and iteration use
  admissible tree lifts. See also the later
  [operations on safe classes](https://github.com/hiloopai/silmaril-lean/pull/12362).
  They admit uniformity for injections and for lifts factoring
  through the state map. See [the bounded model and the
  counterexample for arbitrary maps](#pools).
- [x] (G4) **Negative** The [Silmaril counterexample](../guides/ssa-pool-bisim-counter.md)
  `no_divAt_on_res` excludes even a divergence test on the
  unrestricted quotient in general. Its two trees are unsafe.
  The check can step on the whole while faulting on the child's
  own part. This violates `LocalEnabled`.
- [x] (G5) Typed thread equality `TEq`, including reflexivity on safe
  trees, frame, transitivity, sequencing, nodes and loops. The pin
  uses lock-precision hypotheses. `Std.precise` supplies both
  owned-part and formula-part precision. **Negative**
  `ReleaseTest.not_reflexive` drops the first premise and
  fails even with total safety. This part cannot fit a pool.
  Compare the [revised general release rule](corrections.md#after-the-pin).
- [x] (G5) [Krishnaswami’s loop uniformity](../guides/ssa-krishnaswami-extensions.md)
  `Machine.TEq.unif` works with safe bodies at both invariants, a
  supported state map and the body equation on the first invariant.
  The adaptation requires lock precision in every part.
- [x] (G6) For regions equal at a type, the
  [composition with (P7)](checks.md#using-the-pool-bridge) gives
  equality of scheduler outcomes including divergence. Apply it
  after typed substitution into a context using
  `Std.teqAt_plug_std`. There is no bound on thread depth.

## Pools

Model §5.10 and pool proofs (`concurrent/proofs-pools.md`). Decision 28 adds a run token taken
by stop, and requires fresh ids from the environment. A refutation for
the former table-only semantics does not settle a law in this model.

- [x] (P0) Fit, outbox and tables, good pools, preservation by steps
  and environment moves, and no fault on finite runs.
- [x] (P1–P3) [Frame and replacement](comparisons/traces.md#pools).
  `FrRel` compares all four observations. Add the frame
  back on return until collection. `LeS.replace` requires
  the source pool good and known, matching thread and stop
  token, W1, persistence, equivariance and no invention.
- [x] (P1) [Trace tests](../guides/ssa-pool-traces.md).
  `PoolTraces.equiv_iff` uses named words for the four observations.
  `History.le_iff` and `History.equiv_iff` admit literal histories
  for the finite tests, including reaching a point of divergence.
  **Negative** `Names.heap_counterexample` refutes the analogous
  infinite test with all future fresh ids fixed. A private lock,
  even after destruction, reserves a name that the test will need.
- [x] (P2) `split_run`, `local_runs` and `merge_run` split
  and reassemble synchronized runs of the two pools, preserving
  the schedule and marks. Splitting uses goodness and (W1).
- [x] (P4) [Pinned contexts](../../../Silmaril/SSA/Krishnaswami/Thread/PoolHoles/Thms.lean).
  `Pool.Holed.le` and `Pool.Holed.equiv` transport comparison
  of two typed fillings with known common support. They use
  persistence, (W1), equivariance and no invention.
  [Representation of a context](#adequacy) is a separate question.
- [x] (P4) [Recursive contexts](../guides/ssa-pool-contexts.md).
  `plug_safe`, `plug_le` and `plug_equiv` allow infinitely
  many addresses, with common finite support, known addresses,
  monotone posts and a one-head typing certificate. The comparison
  needs persistence, (W1), equivariance of the machine and
  interpretation, and no invention. Repeated silent holes use
  the least solution, hence can diverge.
- [x] (P5) `exitsTo_closed_iff_ends` and `diverges_closed_iff_divAt`
  use equivariance, safety with empty main stop post, fitting
  resources, known run tokens and a known main id. The exit
  comparison also needs no invention and known initial world support.
  The final pool has flushed its resources and the environment is still.
- [x] (P6/G6) [Typed fillings](../guides/ssa-pool-bisim.md#contexts-and-divergence).
  `Fill.TRef.ctxLe` and `Fill.TEq.ctxEq` apply to non-stopping
  `Holed` programs with a token-free initial part, known names,
  fitting frame and nonempty formula type. They give freedom from
  faults and inclusion or equality of outcomes. `Fill.CtxEq.diverges_iff`
  compares possible divergence. Blocked runs contribute no outcome.
- [x] (P7 finite) Unfolding, truncation, `TEq.showsFin` and
  `poolBridgeTFin` give ends and covers. `TEq.equivS_of_depth` and
  `poolBridgeT_of_depth` give all four observations for bounded
  thread-node depth. The bounded bridge requires monotone posts,
  (W1), persistence, equivariance and no invention.
- [x] (P7) [New unbounded comparison](../guides/ssa-pool-bisim.md).
  `Machine.TEq.equivS` compares ends, covers, divergence at a
  position and infinitely many environment moves. It uses (W1),
  persistence of actions, equivariance of the machine and formula
  interpretation, and no invention of names. It has no restriction on
  branching, depth, lock precision or monotonicity of postconditions.
  `Ref.poolBridgeT` builds the pinned `PoolBridgeT` from local
  actions, equivariance, no invention and (W1). `PoolBridgeT.inf`
  projects the formerly open `PoolBridgeTInf`. Truncations alone can
  introduce divergence at the cut.
- [x] (P8) [Ordered (P7)](../guides/ssa-pool-bisim.md#ordered-p7-at-a-thread-node).
  `Machine.TRef.leS` gives inclusion of all four observations.
  It matches safe segments in one direction and tests every
  continuation at a thread action. The bridge uses the hypotheses
  of (P7) above. The preorder proofs also use precision and
  monotonicity. `PoolBisim.strict_fork` separates the directions
  of `TRef` without asserting strict inclusion for the pools.
- [x] (P8) [Order congruences](comparisons/traces.md#pools).
  Right bind uses monotone posts. Left bind needs non-stopping
  prefixes and two safe composites. Fork compares both
  continuations and feedback needs a common monotone invariant.
  `LeS.of_segFam` compares actual continuations at ends,
  with known part names and a common universe.
- [x] (P9a) [First segments](../../../Silmaril/SSA/Krishnaswami/Thread/PoolBridgeCut/Thms.lean).
  `Pool.LeS.of_cut` and `Pool.EquivS.of_cut` lift nominal
  refinement and agreement on cuts of supported safe trees.
  These tests compare the actual ends, including continuations.
  Require equivariance of actions and formulas, no invention
  and (W1). `Pool.Equiv.of_agreeNom` specializes the result to
  safe embeddings of base trees when the names of the part are known.
- [x] (P9b) [Later proof](../guides/ssa-krishnaswami-extensions.md).
  `Pool.Le.refNom`, `Pool.Equiv.agreeNom` and
  `Pool.equiv_thrF_iff` recover comparison along frames from
  the comparison of embedded model trees at a token-free part.
  The equivalence keeps safety of both embeddings and the support
  and machine hypotheses. The
  [converse for arbitrary nodes](corrections.md#beyond-dc29232) fails.
- [x] (G4, P8) [Safe quotient](../../../Silmaril/SSA/QuotientIteration/README.md).
  `Typed.seq_proj` and `Typed.dagger_proj` compute on representatives
  of supported families with monotone intermediate assertion and
  invariant respectively. `eval_injective` compares classes at
  legal entries. General many-to-one uniformity fails even for safe
  all-parts classes. See [the exact directions](corrections.md#pool-uniformity).
- [x] (G4) `Bounded.model` gives a complete nominal Elgot monad
  on classes admitting a representative with bounded return names.
  An arrow must have a uniform bound relative to parameter and
  input names. Internal allocations and loop length are unbounded.
  `observe_injective` reflects class equality and `observe_dagger`
  identifies iteration. `NameLoss.no_bounded_source` rules out
  every such representative for the separating source arrow.
- [x] Decision 30. [Deadlock outcomes](../guides/ssa-deadlock-outcomes.md)
  record exits, divergence, deadlock and faults separately.
  `Locks.swap_counterexample` gives equal legacy scheduler results
  but different possibilities of deadlock. Without faults,
  `eq_iff_legacy` requires precisely the extra agreement on blocking.
  `blocked_closed_iff` extends (P5). With equivariance and no
  invention, `pool_total_iff` requires a nonempty set of framed exits
  and no other observations.
- [ ] **Research** Extend the open-pool laws to an order that records
  blocking and respects levels and obligations. A blocked action may
  have an enabled peer. The closed observation theorem does not
  establish congruence of the stronger order.

## Laws

Equations §4 (`concurrent/equations.md`), laws and soundness proofs (`concurrent/proofs-laws.md`).
(D8–D11) require a concrete preorder, congruence, frame and satisfaction
of each applicable law. `EqSem.ofSafe` gives validity of both sides
but does not compare their observations.

- [x] (L1) [Ghost, heap and up-to laws](comparisons/contexts.md#laws).
  Moving-frame agreement implies pool equality by (P9a).
  Exchange of local actions requires separate fault-free inputs,
  support and nonempty results. The up-to laws use determinate
  footprints, substitution-closed laws and explicit typings.
- [x] (L1) **Semantic equations** [Action and independent havoc](comparisons/contexts.md#laws).
  `Motion.commute` and `past` use a determinate owned
  family, known support, W1, equivariance, no invention
  and a local action enabled on the remainder with nonempty
  results when defined. Exchange needs `NoFree` so the
  action cannot enlarge the set of compatible frames.
  Absorbing the earlier of two resets uses W2 instead.
  `standard_commute` excludes free. `standard_past`
  covers all five standard actions. Both give `TEqAt`
  and `PoolEqAt` for valid endpoints with threaded tails.
- [x] (L1) [Derivations under two additional rules](comparisons/contexts.md#laws).
  `ActionRules.exchange` and `absorb` build the endpoint
  typings from a typed suffix. `of_pinned` includes the
  pinned proofs. `sound`, `mixed` and `ctxEq` validate
  the extended signature, including effect transfer.
- [x] **Negative** Removing `NoFree` from exchange fails
  even with precise havoc at an independent cell.
  `FreeGuard.sequential` gives agreement at every fixed
  frame, but an intermediate frame can fit in only one
  order. `separated`, `not_pinned` and `not_derivable`
  exclude open refinement in that direction and equations
  at either flag in both tables. `repeated` still derives
  absorption on this input in the extension.
- [x] (L1) [Original concurrent table](https://github.com/hiloopai/silmaril-lean/blob/a5729ba7b7bf7594369861f6b41c05b30d21d247/docs/projects/compilers/ssa-v2/comparisons/havoc-derivations.md).
  `read_commute` and `read_past` derive both laws with
  a precise reset part, independent read contract and
  suffix typed at the separated post. `free_past`
  derives absorption when the reset predicate entails one
  named cell. Both flags and arbitrary remainders work.
- [x] **Additional pinned derivations.** See the
  [table by action and flag](#havoc-in-the-original-concurrent-table)
  for later proofs and the remaining cases.
- [x] (L3a,b,c,e) `PiSafe` checks generators, segments and
  continuations. Read-only preserves the part and obligation.
  Duplication and commutation need unit exit effect. Discard
  also needs totality. `exit_names` recovers the nonblocking
  clause on names from support, persistence, W1 and no invention.
  For L3(a), [`SSA.NonblockingPaths.nbAt_iff`](comparisons/nonblocking-paths.md#public-clients)
  tests completion on the same covered finite observer path, even
  with repeated states. Thread steps can differ. Completion permits
  stationary divergence and makes no claim about infinite observer
  paths or fairness.
  For [one action followed by return](comparisons/nonblocking-paths.md#one-action-and-the-additive-reset),
  `SSA.NonblockingPaths.Op.psiNb_iff` requires some legal step
  preserving the frame for every fitting frame and finite set of
  names to avoid. Reset to zero has a unique successor everywhere
  but cannot preserve frame 1 at part 0. Allowing an unchanged
  state restores nonblocking without persistence. The bind and
  loop hypotheses remain unchanged.
- [x] (L3d) **Negative** `DetCounter.det_false` and
  `DetCounter.det_nb_false` refute weaker forms. Keep nonblocking
  on both sides, determinism and totality on the right and the
  refinement premise (`RefNom.agreeNom_of_det_total`, `teqAt_det`).
  Silmaril’s [determinism rule](../guides/ssa-deterministic-rule.md)
  adds `det_without_left_nb_false` and interprets the extended
  inner derivations by `Der.std_eq` at both typed and pool
  equality. `sequential_det` accepts a pool-only premise for
  embedded trees with a token-free witness for every input heap.
  **Conjecture** Does a pool-only refinement premise suffice
  at general thread nodes?
- [x] (L4) [Structural rules](comparisons/contexts.md#laws).
  Equivalence, domain union and restriction, existence and
  congruences use `EqSem`. β, η, unfolding, naturality and
  diagonal have same-tree proofs. `variant` derives the square
  rule semantically with well-founded decrease on recursive
  entries. `extensional` constructs a derivation with both
  η typings.

- [x] (L4) **Later** [Derived store equations](comparisons/contexts.md#laws).
  `Stores.forward` needs two partial suffix typings.
  `dead_read` hides the value witness. `dead_store`
  needs the suffix equation with havoc at **every**
  cell value. `dead_before_havoc` uses idempotence.
  These are derivations in the pinned thread calculus.

- [x] (L1, L4) [Derived label and receiver equations](comparisons/contexts.md#laws).
  `Calculus.exists_label` handles any label shape with
  partial typings at the target. `dead_block` needs no
  typing of unreachable labels. `hv_app` and `ignores_app`
  allow the removed footprint to depend on the argument.
  `dead_up_to` replaces the receiver on **both** sides.
  The original receiver need not ignore the cell. These
  syntactic rules use substitution-closed laws.

### Havoc in the original concurrent table

This L1 addendum includes the [derivations](comparisons/havoc-derivations.md)
through [#12655](https://github.com/hiloopai/silmaril-lean/pull/12655).
Import `Silmaril.SSA.HavocDerivations.Thms`. Names below are in
`SSA.HavocDerivations`. Use `CDer` with `Std.specs`, `Std.eff`
and `Std.ax`, a precise reset predicate `Q` separate from the primitive's
input and any concurrent remainder. The suffix needs a partial typing at
the split postcondition. It may use the response or perform thread operations.

Write `H` for havoc of `Q`, `A` for the action and `r` for the suffix.
**Exchange** compares `H A r` with `A H r`. **Absorption** compares
`H A H r` with `A H r`. Weaken `Q` under the action result.
Both flags work unless indicated. The outer flag (`true`) admits
the thread and lock laws. The inner flag (`false`) excludes them.

| Input and action | Exchange | Absorption |
| --- | --- | --- |
| Any precise part, read | `read_commute`. Unknown contents by `read_any`. | `read_past` or `read_any`. |
| Write the value already present | `write_same` | `write_same` |
| Reset part entails emp, any primitive including free | `empty_placement` | `empty_placement` |
| Reset part entails one named cell, any primitive | `cell_commute_of_ignores` with a suffix equation. Unrestricted free exchange is false. | `cell_past`, including a changing write, choice and free. `repeated` covers the two-cell free counterexample. |
| Allocate, incoming reset part of size at most one | `alloc_small` | `alloc_small` |
| Allocate, any uniform finite bound on the incoming part | `alloc_bounded` at the outer flag | `alloc_bounded` at the outer flag |

The allocation bounds leave **refills unrestricted in size**.
For either placement, `response_iff` reduces derivability for all
frames and typed suffixes to returning the response in the empty frame.

**Unbounded allocation.** `cover_iff` characterizes covers by one
existential witness over a standard value type and predicates
represented by thread formulas. Exactly the uniformly bounded inputs
admit such a cover. `chains_no_cover` excludes that proof method for
precise chains of arbitrary length. `alloc_cover` gives one outer
derivation per size bound. `covers_input` and `pools_of_cover`
yield validity of both endpoints and open-pool equality on the full
input. They give neither a single unrestricted proof nor a refutation
of derivability.

- [ ] **Conjecture** Single allocation derivations for larger inner
  inputs or unbounded outer inputs. For general precise predicates,
  decide both placements across changing writes and choice and
  absorption across free. For a named cell the changing-write and
  choice exchange tests still need a result for arbitrary suffixes.

### Thread laws

For (L2), §4.12, the authoritative list is the **15 fields** of
`SSA.Ref.PoolThreadLaws` (`lean/SSA/Conc/EqPoolGoals.lean`). At the pin three source proofs in
`lean/SSA/Thread/PoolLawGoals.lean` apply to specified fields.
[Later revisions](corrections.md#after-the-pin) add join–join and
all seven detach cases. Check each on genuine safe inputs under the run-token
semantics. In particular, compare the safety-only tree statements to
the typed term laws. An impossible pair of safety premises would not
demonstrate an optimization.

Krishnaswami’s [eight adapted proofs](../guides/ssa-krishnaswami-extensions.md)
and the three pinned proofs cover **11** fields. The
[new fork proofs](../../../Silmaril/SSA/ThreadLaws/README.md)
cover the remaining **four typed equations**. For each field
marked “Later” use `SSA.Ref.poolLaw_` followed by the field name.
See the [public imports](extensions.tsv).
[`SSA.OuterSoundness.sat_standard`](../guides/ssa-outer-soundness.md)
instantiates **all 15 typed laws** in the standard model.

The [later law record](corrections.md#fork-motion-and-contextual-equality-at-b387723)
also has all 15 fields proved, for Krishnaswami’s **changed**
premises and terms. The table below concerns the original pin.

The raw `forkJoin` field is **false**.
`Silmaril.SSA.ThreadLaws.Nested.not_poolThreadLaws` rules out the
entire pinned record on the standard heap over integer names for
any effects. `scoped_region` proves that every region denotation
scopes the child’s return. `forkJoin_scoped` and `forkJoinAt`
apply even when the child blocks, diverges or forks.

| Field | Proof on the pinned model or obligation |
| --- | --- |
| `forkJoin` | **Negative** `Nested.not_forkJoin` refutes the raw field. Both trees are safe. In the parallel tree the nested child stops and the parent can join and diverge. In the serial tree substitution enters the child, which blocks. [Krishnaswami’s later proof](corrections.md#restricted-fork-and-join) restricts the law and discharges the added premise on terms. |
| `forkFork` | New `Silmaril.SSA.ThreadLaws.forkFork` exchanges the splits in an equivariant model with (W1). The children need no termination or locality premise. |
| `joinJoin` | Later. Exchange joins. |
| `detachFork` | Later. Move detach past creation. |
| `detachJoin` | Later. Remove a handle beside a wait. |
| `detachDetach` | Later. Exchange two detachments. |
| `detachNewlock` | Later. Retain freshness and the lock formula. |
| `detachAcquire` | Later. Account for blocking. |
| `detachRelease` | Later. Requires `∀ p, LocksPrecise T.sem p`. Silmaril’s `SSA.Std.poolLaw_detachRelease` discharges this extra premise. |
| `detachDestroy` | Later. Preserve the transfer of the invariant. |
| `newlockDestroy` | `poolLaw_newlockDestroy` uses equivariance and (W1). |
| `acquireAcquire` | `poolLaw_acquireAcquire` uses safety. Equality here can hide deadlock. |
| `acquireRelease` | `poolLaw_acquireRelease` uses the whole lock. With a share, check the one-way `LeS.acquire_release`. |
| `forkFirst` | New `Silmaril.SSA.ThreadLaws.forkFirst` requires a local child valid in total mode with the obligation token, partial validity of both sides and the machine hypotheses of `forkPast`. |
| `forkPast` | New `Silmaril.SSA.ThreadLaws.forkPast` moves a fork past a local region valid in total mode. Require partial validity of both sides, local actions, no invention, equivariance and (W1). No fairness or determinism premise. |

- [x] [Krishnaswami’s path condition](../../../Silmaril/SSA/ThreadLaws/README.md).
  `SSA.Pool.EquivS.fork_join` takes safety of both trees and
  `ChildStops`, excluding child responses along any finite path
  to a return. `CTm.den_childStops` discharges it on terms.
  `ReservedName.separates` shows that this condition is weaker
  than scoping even on the two-sided safety domain.
- [x] §4.12 [Commuting local regions](../../../Silmaril/SSA/ThreadLaws/Commute/Thms.lean).
  `derive_framed` uses substitution-closed laws, two total local
  prefixes, precise formula input for the unit-returning child,
  formula output and a partially typed continuation. It derives the
  outer equation by fork-first, fork-past and fork-join.
  `pools_framed` proves it directly from validity.
- [x] **Historical reconstruction** [Absence test](comparisons/contexts.md#historical-l2-and-the-earlier-parallel-calculus).
  `join_join` and `detach_join` distinguish order in a finite
  experiment that reinstates the old stopping test.
  `stop_needs_token` rules out that test for a pinned observer.

### Failed and deferred equations

- [x] **Negative** §4.13. [Typed heap interference](../guides/ssa-heap-interference.md).
  `exhale_inhale`, `write_refill`, `havoc_write`, `replace` and
  `discard` give both partial typings and refute pool equality.
  A competitor can inhale the cell during the temporary loss of
  ownership. Finite coverage detects the gap. `fixed_readOnly`
  holds for the discard prefix but `not_moving_readOnly` rules out
  the concurrent predicate. `Counterexample.not_derivable`
  excludes both equation flags.
- [x] **Negative** [Dropping totality](../../../Silmaril/SSA/ThreadLaws/Commute/README.md).
  `not_commute_child`, `not_forkFirst`, `not_commute_parent`
  and `not_forkPast` compare a spin with freeing a cell.
  All eight closed programs have only divergence as an outcome.
  Beside an environment, one order can diverge after the cell
  is claimed. The other cannot even cover that environment state.
- [x] **Negative** [Shared acquire–release](../guides/ssa-thread-counterexamples.md).
  The parent holds the lock and waits on the child, which has
  a half share. In `shared_counterexample` keeping the pair
  gives only deadlock, hence an empty outcome set. Removing
  the pair permits a unit exit. The context uses a partial
  join. The whole-lock axiom and the one-way share law stand.
- [x] **Negative** §4.13. `ids_counterexample` separates using
  a fresh relay to join a thread from using the original id.
  Both closed programs have total typings. The equality of
  the two returned ids is observable even under renaming,
  without adding an instruction to compare ids.
  `borrower_not_derivable` and `relay_not_derivable` exclude
  both flags in the standard model.
- [x] **Negative** [Earlier two-thread examples](comparisons/contexts.md#historical-l2-and-the-earlier-parallel-calculus).
  Havoc contains inhale and fails the child or parent locality
  test in `forkFirst` or `forkPast`. Equality of two resource
  tests in fixed frames misses a competitor's intervening moves.
  The premise of `congFork` entails open-pool equality.
  `free_havoc` refutes refinement from free first to havoc
  first with a stationary peer. `tests` refutes refinement
  by changing the frame. Both embed safe `GhostHeap.HM`
  trees with distinct locations and empty tokens. These
  semantic comparisons use the earlier machine.
- [x] §§4.6, 4.9, 4.14. **Negative** [Threaded loop rules](comparisons/contexts.md).
  In the standard heap, `Feedback.simulation_square` derives
  the round premise for a deterministic total exhale. The
  conclusion fails. `ignores_premise` proves absorption
  for a round reset at the back edge. The original deterministic
  loop fails absorption. A competitor can inhale an exact cell
  that a silent loop never releases. `simulation_not_derivable`
  and `ignores_not_derivable` exclude both flags. Finite
  observations of an open pool suffice for both failures.
- [x] **Repair** `Feedback.ignores_variant` uses a well-founded
  equivariant decrease on the original body, a valid base
  and invariant transformer, and absorption for the modified
  body. It works in an equivariant model of the semantic
  equations with W1. `havoc_variant` instantiates it at an
  arrow with a determinate footprint. See [base M9](assertions.md#ghosts)
  for the sequential result.
- [ ] **Research** §4.14. Non-pure simulation preserving
  resources and names without a variant, commutation under independence, determinism
  across thread formers, nonlocal fork motion and general signature
  axioms. Separate equality of exits from equality including divergence.

## Adequacy

Model §§5.11–5.13 maps (D1) to (M1), (D2–D7) to (K3–K4, M7),
(D8–D11) to (P1, P4, L1–L2, L4), (D12) to (L3, T4) and
(D13) to (K5, K8, P0, P5–P6). The proposed comparison of inner and
outer equality also needs (P7). Check the assumptions of each instance
before composing them.

- [x] (T1, T1′ standard) [Closed pool safety](../guides/ssa-closed-pool-safety.md).
  `standard_valid`, `standard_triple` and `standard_tripleTotal`
  use the pinned inner laws and effect preservation for typed
  equality. `standard_total_progress` gives an exit after every
  prefix when the total judgment restores the initial obligations.
- [x] (T2/T3 inner regions) `Std.CEq.teqAt_std_inner` and
  `Std.CEq.teqAt_ctx_std_inner` admit `eq-effect`. The
  [pool bridge](checks.md#using-the-pool-bridge) then compares the
  full outcomes. Use `Std.CEq.out_ctx_std_inner` for open terms
  and `out_closed_ctx_std_inner` for closed programs.
  The equation has flag `false`, excluding thread
  and lock laws. The context may be typed with any rules.
- [x] (T2 full) [Pinned typed equations](../guides/ssa-outer-soundness.md).
  `SSA.OuterSoundness.standard` covers every standard derivation.
  Use `region` and `label` for safety and pool equivalence including
  divergence and infinite interaction at any depth. `mixed` interprets
  the inner flag by typed thread equality and the outer flag by
  pool equality. Only inner premises may change effects. Apply
  (P7) to the inner conclusion. This avoids both the refuted raw
  law package and unrestricted effect transfer for pool equality.
  The general `sound` theorem needs valid specifications and axioms,
  locality, equivariance, no invention, (W1), (W2) and precise locks.
- [x] (P4/T3) [Typed contexts](../guides/ssa-context-holes.md).
  `Std.covers_std` represents each typed region or label context
  by **one** program in `Ref.ContextHoles` for all syntactic
  substitutions. `Program.le` also admits semantic fillings.
  `image_toFill` characterizes them by equivariance and independence
  of the obligation token. `le_iff_contextLe` reflects refinement
  by testing open pools, including the identity context.
- [x] (T3) [Both flags](comparisons/contexts.md#adequacy).
  `pinned_ctxEq` handles the pinned programs with holes.
  `typed_out` gives fault freedom and equal scheduler outcomes
  for typed contexts with compatible frames, including divergence.
  Neither comparison identifies all possible deadlocks.
- [x] (P4/T3) **Negative** `no_representation` and `not_holed`
  refute exact representation in `Pool.Holed` even at one
  entry. An inhale returns the same unit but demands different
  obligation handling at the hole. `covered` gives the repair
  on equivariant, obligation-independent fillings.
- [x] (P4/T3) [Observational repair](https://github.com/hiloopai/silmaril-lean/blob/0951e1770744817bb0a09d73e06d593abca6b0ac/docs/projects/compilers/ssa-v2/comparisons/contexts.md#exact-trees-and-scheduler-outcomes).
  `Observed.represents` covers the counterexample. Read
  the known owned cell after the choice and select the
  token at the call. This extra read changes the tree.
  Scheduler outcomes agree for every valid equivariant
  region filling and known compatible frame.
- [x] (P4/T3) [Changing the hole contract](https://github.com/hiloopai/silmaril-lean/blob/a5729ba7b7bf7594369861f6b41c05b30d21d247/docs/projects/compilers/ssa-v2/comparisons/contexts.md#changing-the-hole-contract-throughout-a-safe-program).
  For the hidden choice, `Reindex.exact_cells` keeps
  the token with the caller in both branches.
  `ctxEq_iff` and `represents_iff` compare this and the
  branch-dependent contract across safe programs, including
  forks and loops. Exact representability changes. Closed
  equality and existence of observational representatives
  coincide. `distinguishes` separates return from divergence.
  `tail_represents` uses a supported selector on the prefix
  result and a framed contract check.
- [x] **Negative** [Three closed tests](https://github.com/hiloopai/silmaril-lean/blob/a5729ba7b7bf7594369861f6b41c05b30d21d247/docs/projects/compilers/ssa-v2/comparisons/contexts.md#which-context-comparison).
  The same pair agrees in the pinned `Pool.Fill.CtxEq`, in
  recursive hole trees (`treeCtxEq`) and in all syntactic
  contexts (`out_context`). The open end sees a different
  lock formula. Even their conjunction cannot reverse P6.
- [ ] **Conjecture** Can every typed context be represented
  up to these observations? The read construction needs
  a selector and a readiness invariant for its prefix.
- [x] (T4) [Effect transfer](../guides/ssa-outer-soundness.md).
  Inner equality preserves all three predicates. `region_iff`
  and `label_iff` reflect pool equality into typed equality for
  embedded model trees with empty lock and thread tokens admissible
  at every tested heap. **Negative** `not_keepsEffAt` refutes
  unrestricted pool transfer for each of read-only, determinism
  and nonblocking. `roundTrip_not_inner` separates the equation
  flags by a typed lock program in an inhabited environment.
- [ ] **Research** (T4) Identify replacement predicates for general thread nodes.
  Compare [Krishnaswami’s later counterexamples](corrections.md#beyond-dc29232)
  and the earlier proposal of a deterministic fork effect.
- [x] (T5) [Closed-program effects](../guides/ssa-effect-results.md).
  `SSA.EffectResults.standard` takes a closed
  single-exit typing and starts with empty lock and thread tokens.
  In any compatible frame `nb` gives nonfaulting nonempty
  outcomes. `det` gives a singleton, possibly divergence.
  `ro` gives divergence or an exit with unchanged heap and
  no bound names. Both `det` and `ro` exclude reachable thread nodes.
- [x] **Negative** `concurrent/lean.md` §7 item 7(c)(xi).
  `Conflict.conflict_on_empty` gives a closed partial program
  with the effect of return and a reachable blocked inhale.
  `standard_blocked_iff` characterizes this obstruction for
  `nb`. `standard_progress` excludes effect transfer and
  `standard_nonblocking` requires uniformly available inhales.
  A blocked path can coexist with a successful path, so this
  example is consistent with (T5).
- [x] [Standard programs](declarations.tsv).
  `Std.prog1_returns` and `Std.prog2_runs` exclude faults,
  divergence and blocking beside any initial heap. The first
  also forces every exit to return 1. `Std.prog3_ctxEq` compares
  the heap round trip with exit 7 in the typed filling semantics.
- [x] [Lock program](../guides/ssa-typed-memory.md). With natural-number
  names, `prog2_returns` limits every source exit to 0 or 1 beside
  any heap. `locking_values` proves **both** values possible and
  no others on completed schedules from the empty heap, for each
  whole-cell memory model and race policy.
- [x] **Negative** §6.4. [Converse of (P6)](../../../Silmaril/SSA/ConcurrentCompleteness/README.md).
  In `tree_counterexample` two standard allocations return a
  lock with an empty invariant at levels 0 and 1. Both have the
  same typing. `forget_plug` and `forget_context` preserve
  identity of the erased trees in explicit recursive and
  syntactic contexts respectively. Even a stationary open end
  sees the formula in the final table. `poolEqAt_iff` requires
  equal levels.
- [x] **Negative** [Original observer](https://github.com/hiloopai/silmaril-lean/pull/12471).
  `SSA.ConcurrentCompleteness.not_complete` refutes the converse
  with both validity premises and the unchanged `Pool.Fill.CtxEq`.
  `ctxEq_of_marker` uses two equivariant formula maps agreeing
  with the identity on satisfiable invariants. This handles the
  pinned `Pool.Holed` continuations even where erasure alone
  does not justify them. `region_returns` witnesses a scheduler
  exit from the empty heap. The allocated lock remains live.
- [ ] **Research** Decide which converse to seek if open ends
  hide formulas or all locks must be destroyed. See also
  [theory morphisms and completeness](assertions.md#morphisms).

## Fairness

See the [comparison of fairness notions](comparisons/contexts.md#fairness).
The fork plan §§4, 7, stage 9 is a proposal. (K8) concerns **all**
schedules of totally safe programs. It does not implement fairness.

- [x] Stage 8 [spin locks](assertions.md#ra).
  `Spin.diverges_iff` characterizes implementation divergence
  by table divergence **or a reachable retry**. `Spin.poll_diverges`
  separates the models even with one thread. A stale held bit may
  be selected repeatedly after the lock is free.
- [x] `Spin.completion` gives a possible exit after **each** finite
  prefix under abstract totality. `Spin.no_fair_path` excludes an
  infinite path if every suffix with continuously available advancing
  turns eventually takes one. The latter condition constrains
  message selection as well as scheduling.
- [x] Stage 9 [Fair scheduling](../guides/ssa-fair-pools.md).
  `scheduled_iff` characterizes weak and strong fairness with
  absolute deadlines. Each turn has finitely many eligible ids.
  Strong mode retains deadlines between eligible turns.
  **Negative** `ageing_starvation` refutes strong fairness of
  ageing only enabled competitors on a growing availability trace.
  `Ageing.weak` proves weak fairness.
- [x] On **actual blocking pools** the proposed integer rule
  realizes exactly strong fairness (`Path.aged_iff`). Only a rival
  acquisition can disable a waiting live thread without selecting
  it. All contenders then age together. `runAged_eq` compares
  outcomes even for unbounded pool growth.
- [x] `History.extend` extends every finite record to a possible
  finite finish, fault, block, bottom or a strongly fair infinite
  path. In an equivariant machine `runFair_eq` preserves exits
  and faults and can remove divergence. `diverges_iff` allows
  a reachable bottom within a turn as well as a fair infinite
  schedule. `bottom_no_path` shows why the first case matters.
  The handler is relational.
- [x] `Weak.discharge` and `Strong.discharge` prove eventual
  discharge given eligibility and a nonincreasing natural rank
  that drops on transfer or an owner turn while pending.
- [x] [Resource duties](../guides/ssa-fair-pools.md#obligations-in-concurrent-separation-logic).
  `Owed.eventual` uses weak fairness and a natural rank.
  `Execution.acquire_strong` assumes publication or a duty to
  publish while the waiter occupies its slot. For weak fairness
  `acquire_weak` also needs publication to persist while waiting.
  These are legal resource-annotated turns.
- [x] [Private CAS words](../guides/ssa-fair-pools.md#cas-and-propagation).
  `FairDiverges.project` needs weak thread fairness, propagation
  and `Unblocked`. It yields possible abstract divergence.
  A total table triple supplies the last premise and excludes fair
  implementation divergence. **Negative** `fork_starvation`
  gives a strongly fair propagating spin trace on which the child
  never acquires the lock.
- [x] [Polling a shared flag](../guides/ssa-fair-pools.md).
  `flag_returns` proves eventual return of the parent with
  weak scheduling fairness and propagation. The child keeps
  running. `stale_forever` and `starved_reader` separate the
  two premises. `flag_delay` excludes a uniform bound even with
  strong fairness. The general reader theorem requires a stable
  signal. This program uses unannotated RA trees.
- [ ] **Research** Relate physical CAS fairness to fairness of
  legal resource transfers and the propagation test to fairness
  of execution graphs. Compare cyclic duties with ranked discharge.
