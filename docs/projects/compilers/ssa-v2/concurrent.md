# Concurrent λ_lab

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

- [ ] §§1–2. Signature, specifications, values, one stoup, typed labels,
  logical variables, thread ids and locks. Compare semantic assertions
  with closed syntactic formulas, fractions and levels. Match (E1–E7),
  (F1–F9) and their uses. **Gap** Entailment and effect-order calculi
  are parameters (§3.13).
- [ ] §§3.1–3.10. Subtyping, ghost formers, effects on exits, partial and
  total typing. Track availability and precision at every environment.
  Total refill and fresh-inhale rules of the earlier calculus are omitted.
- [ ] §§3.11–3.12. Fork, join, detach, newlock, acquire, release, destroy.
  Distinguish formula identity from equivalence of assertions. Child
  results are communicated by resources. Join returns no child value.
- [ ] (S1) Intrinsic shape, `LTm.emb`, `CTm.erase`, `CTm.erase_emb`
  and strengthening. Erasure is partial at live ghost binders and thread
  nodes. Check the paper's syntactic criterion for its domain.
- [ ] (S2–S3) Renaming, weakening and substitution. (S5) Eliminate frame.
  Check closure of signature axioms and of effect predicates under
  substitution, `cDer_iff_noFrame` and the `Std.MetaAx` instances.
- [ ] (S4) Stoup substitution, with no `ro-inv` in the derivation.
  Equation substitution needs four typing witnesses. **Open** Allow
  `ro-inv`, including its occurrence away from the substituted stoup.
- [ ] (S6) Generation (`cDerOn_iff_gen`) and leaf inversion by former.
  One block of structural rules suffices locally. Fresh binders and
  stoup lets need the disjunction/existential tree.
- [ ] (S7) β and stoup-β under the indicated rule restrictions.
  Fix-β yields partial mode. Arrow β needs `CEffAlg.WkBound` and
  preserves effect predicates. Check the required `LeEnv` instances.
- [ ] (S7) η by direction. Zero needs no typing premise, top goes
  forward, conjunction backward, arrow forward off bottom and backward
  with a representing effect. **Gap** Decision 33 proposes (F9) at
  bottom. Check the [later arrow proof](corrections.md#after-the-pin)
  under [decision 42](corrections.md#preconditions-and-typing).
- [ ] (S7) `CTm.Sim`, `CDerOn.sim`, `CDerOn.newlock_precise`,
  `Std.rewrite_typing` and `Std.prod_eta`. The pin adds product η
  forward using equality in **every** environment, generator congruence
  and derivation restrictions. **Negative** Formalize the examples
  against reverse product η and both sum η directions in
  `Conc.MetaEtaVal`. Keep these examples on the pinned rules.
  [Decision 41](corrections.md#preconditions-and-typing) changes the
  premises that made the examples work.
- [ ] (S7) Observe, discard-new, inhale/exhale cancellation, exhale
  weakening and widening, and four ghost commutations. **Negative**
  `not_inhale_jump_fresh` refutes forward typing for new-inhale.
  **Open** Remaining directions, fresh-name commutations, meet of label
  effects, fix-nat, fix-diag and the thread laws. For each record whether
  safety, the effect or only its predicates survive.
- [ ] (S8) `LAx.cder_reg`, `LAx.cder_lab` lift one unrefined axiom
  except uniformity when both sides have refined typings. **Open**
  Intermediate typings for congruence and transitivity.
- [ ] (S9, S12) **Open** Specify conservativity and ghost erasability.
  (S11) is (T4).
- [ ] (S10, S13, S14) One inductive family for typing and equality,
  rule-restricted `CDerOn`, `cDer_iff_noThen` with sub-effect, derived
  spawn and par including obligations. Audit generated constructors
  and their rule restrictions.

## Safety

Model §§5.1–5.7 (`concurrent/model.md`) and safety proofs (`concurrent/proofs-safety.md`). For (M0–M12),
including (M6′), and (A1–A6) see [executions](assertions.md#executions),
[ghosts](assertions.md#ghosts) and [parallel execution](assertions.md#parallel).
(M4, M6, M8–M12) are comparisons with the one-frame theory.

- [ ] (K1) Tokens, partial joins, cancellation, obligations, support and
  (W1) for parts. Compare `Thread.Tok`, `Thread.Obs`, `part_W1` and
  `lpart_W1` with the [existing CSL](integration.md#separation-logic).
- [ ] (K2) Equivariant scheduler and pool agree on exits modulo fresh
  names, fault, blocking and divergence. Cover the four `run` iff
  theorems and a scheduler that chooses only enabled steps.
- [ ] (K3a–e,g) Safety under return, bind, frame, consequence and
  invariant/variant loops. Total implies partial. Distinguish the
  greatest and least safety predicates and chosen and determined splits.
- [ ] (K3f,h,i) `Safe.safeDTot_op` covers one node in total mode.
  **Gap** General total tree transfer and equivariance/name forgetting
  for safety with a chosen formula.
- [ ] (K4–K5) All seven node clauses, world preservation,
  `GoodPool.run_safe` and the postcondition with frame and residual
  resources. Retain (W1), support and registry hypotheses.
- [ ] (K6–K8) Waiting under a level discipline, `GoodAt.enabled_nonempty`,
  `GoodPool.run_total` and `run_tripleTotal`. Distinguish absence of
  deadlock and absence of infinite runs. Check the measures and
  obligations under dynamic fork.

## Segments

Model §§5.8–5.9 and monad proofs (`concurrent/proofs-monad.md`). Preserve exits, divergence at
a position, positions covered and infinite interaction with the environment.
Combining the three non-exit observations can invalidate nonblocking.

- [ ] (G1–G2) Plain and nominal segments, waiting, monotone bind,
  iteration and the four complete Elgot laws. Compare supported maps to
  the plain-set interface and discharge strength.
- [ ] (G3) `Machine.seg`, `agreeNom_iff_segFam` and `refNom_iff_le`.
  Use fitting environments with names and keep the size hypothesis in
  the reverse comparison.
- [ ] (G4) First-segment bisimulation, uniformity, quotient of supported
  trees, `toRes`, `resLift`, `bisim_iff_segFam_cutCls` and `Bisim.tEq`.
  **Negative** Unrestricted powersets obstruct the proposed greatest
  fixed point. **Gap** Coalgebra comparison, finality or a bounded-ends
  construction.
- [x] (G4) New [interpretations in Silmaril](../../ssa-pool-bisim.md).
  At a fixed type `PoolBisim.safeResToPool_surjective` and
  `safeResToPool_eq_iff` map classes with a safe representative
  onto the typed pool quotient. With `LocalEnabled`,
  `resToPool_surjective` works on all finitely supported trees.
  `resObservations_toRes` computes all four observations at a
  fitting start. The computation rules for bind and iteration use
  admissible tree lifts. They leave open a monad on the pool quotient.
- [x] (G4) **Negative** The [Silmaril counterexample](../ssa-pool-bisim.md)
  `no_divAt_on_res` excludes even a divergence test on the
  unrestricted quotient in general. Its two trees are unsafe.
  The check can step on the whole while faulting on the child's
  own part. This violates `LocalEnabled`.
- [ ] (G5) Typed thread equality `TEq`, including reflexivity on safe
  trees, frame, transitivity, sequencing, nodes and loops. The pin
  uses lock-precision hypotheses. Check discharge via the standard
  formula grammar separately from the [revised general release rule](corrections.md#after-the-pin).
- [x] (G5) [Krishnaswami’s loop uniformity](../../ssa-krishnaswami-extensions.md)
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

- [ ] (P0) Fit, outbox and tables, good pools, preservation by steps
  and environment moves, and no fault on finite runs.
- [ ] (P1) Frame and unframe simulations. **Gap** Equivalence of
  observations along traces and beside named branching environments.
- [ ] (P2–P3) Split and merge beside a pool placed in the environment,
  replacement of one thread. **Gap at the pin** The new
  [Silmaril pool comparisons](../../ssa-pool-traces.md)
  give word tests for all four observations (`equiv_iff`) and both
  projections of synchronizing runs (`split_run`, `local_runs`,
  `merge_run`). Splitting uses goodness and (W1).
- [ ] (P4) Bind, node, fork and loop congruence, `Holed.le` and
  `Holed.equiv`. **Gap** Arbitrary safe trees containing holes.
- [ ] (P5) `exitsTo_closed_iff_ends`, `diverges_closed_iff_divAt`.
  Keep a known main id, fresh-name renaming, silent steps, flush and
  the child stop postcondition. A child allowed to return breaks the
  forward comparison.
- [ ] (P6) `Fill.ctxLe`, `Fill.ctxEq`. Check the closed-program exit,
  divergence and no-fault observations. Blocked runs contribute no
  outcome.
- [ ] (P7 finite) Unfolding, truncation, `TEq.showsFin` and
  `poolBridgeTFin` give ends and covers. `TEq.equivS_of_depth` and
  `poolBridgeT_of_depth` give all four observations for bounded
  thread-node depth. Account for frame preservation and names.
- [x] (P7) [New unbounded comparison](../../ssa-pool-bisim.md).
  `Machine.TEq.equivS` compares ends, covers, divergence at a
  position and infinitely many environment moves. It uses (W1),
  persistence of actions, equivariance of the machine and formula
  interpretation, and no invention of names. It has no restriction on
  branching, depth, lock precision or monotonicity of postconditions.
  `Ref.poolBridgeT` builds the pinned `PoolBridgeT` from local
  actions, equivariance, no invention and (W1). `PoolBridgeT.inf`
  projects the formerly open `PoolBridgeTInf`. Truncations alone can
  introduce divergence at the cut.
- [ ] (P8) Order versions of frame, replacement, congruence, adequacy
  and segment monotonicity. **Gap** Ordered (P7) at thread nodes.
- [ ] (P9a) `Pool.EquivS.of_cut`, `Pool.Equiv.of_agreeNom`, refinement
  and equality of first segments with identical ends.
- [x] (P9b) [Later proof](../../ssa-krishnaswami-extensions.md).
  `Pool.Le.refNom`, `Pool.Equiv.agreeNom` and
  `Pool.equiv_thrF_iff` recover comparison along frames from
  the comparison of embedded model trees at a token-free part.
  The equivalence keeps safety of both embeddings and the support
  and machine hypotheses. The
  [converse for arbitrary nodes](corrections.md#beyond-dc29232) fails.
- [ ] **Open** Total mode with levels and obligations in the pool
  observation model, monad structure for pool equality at a type,
  and a deadlock-sensitive observation (decision 30).

## Laws

Equations §4 (`concurrent/equations.md`), laws and soundness proofs (`concurrent/proofs-laws.md`).
(D8–D11) require a concrete preorder, congruence, frame and satisfaction
of each applicable law. `EqSem.ofSafe` gives validity of both sides
but does not compare their observations.

- [ ] (L1) §§4.7–4.9. Validate the ghost equations via agreement
  along frames and (P9a). Check `sat_ofPool_inner` and
  `Std.poolEqAt_ax` including each heap equation and the hypotheses
  for commutation. Signature axioms remain obligations for each model.
- [ ] (L3a,b,c,e) Segment predicates, generator laws, `PiSafe`,
  preservation of the part by read-only code, discard with totality,
  duplication and read-only commutation. Check the difference between
  the state-based nonblocking predicate and the clause on names.
- [ ] (L3d) **Negative** `DetCounter.det_false` and
  `DetCounter.det_nb_false` refute weaker forms. Keep nonblocking
  on both sides, determinism and totality on the right and the
  refinement premise (`RefNom.agreeNom_of_det_total`,
  `teqAt_det`). **Gap** Counterexample without left nonblocking,
  inference rule in the derivation family and its pool interpretation.
- [ ] (L4) §§4.1–4.6, 4.11. Structural rules including disjunction and
  existence, all congruences, β, η, fix and uniqueness. Distinguish
  tree identities, derived rules and equality via `EqSem` instances.

### Thread laws

For (L2), §4.12, the authoritative list is the **15 fields** of
`SSA.Ref.PoolThreadLaws` (`lean/SSA/Conc/EqPoolGoals.lean`). At the pin three source proofs in
`lean/SSA/Thread/PoolLawGoals.lean` apply to specified fields.
[Later revisions](corrections.md#after-the-pin) add join–join and
all seven detach cases. Check each on genuine safe inputs under the run-token
semantics. In particular, compare the safety-only tree statements to
the typed term laws. An impossible pair of safety premises would not
demonstrate an optimization.

The [adaptations](../../ssa-krishnaswami-extensions.md) give these
eight proofs on the pinned model, bringing the total to **11 of 15**.
For each field marked “Later” use `SSA.Ref.poolLaw_` followed by
the field name. See the [public imports](extensions.tsv).
One of the other four fields is **false**. In
[`Silmaril.SSA.ThreadLaws.Nested`](../../../../Silmaril/SSA/ThreadLaws/Thms.lean),
`not_poolThreadLaws` rules out the entire pinned package for the
standard heap over integer names, for **any** choice of effects.

| Field | Proof on the pinned model or obligation |
| --- | --- |
| `forkJoin` | **Negative** `Nested.not_forkJoin` refutes the raw field. Both trees are safe. In the parallel tree the nested child stops and the parent can join and diverge. In the serial tree substitution enters the child, which blocks. Prove the restricted law excluding a stop by the body and a return by a child it forks. |
| `forkFork` | Gap. Exchange two splits and two fresh names. |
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
| `forkFirst` | Gap. Local child valid in total mode. |
| `forkPast` | Gap. Local intervening region valid in total mode. |

- [ ] Derive `commute-local` with its formula and precision premises.
  For typed regions a child is already sequenced with stop. Prove
  the term laws or formulate a weaker, satisfiable tree interface.
  Recover the historical
  join/detach counterexamples only for the old semantics. The note
  names removed proofs which are absent from the pin.

### Failed and deferred equations

- [ ] **Negative** §4.13. A temporary gap in ownership can distinguish
  exhale-inhale, write-refill, havoc-write and replacement from atomic
  operations. Test discard with fixed-frame read-only behavior.
- [ ] **Negative** Shared acquire-release can block. Comparable ids
  distinguish the id law. Nontermination spoils fork-first, fork-past
  and commute-local beside an environment.
- [ ] **Negative** The environment can observe changed resources before
  divergence, reordering with inhale, and havoc across free.
- [ ] **Open** §4.14. Fix simulation preserving available resources,
  fix ignoring a stoup, commutation under independence, determinism
  across thread formers, nonlocal fork motion and general signature
  axioms. Separate equality of exits from equality including divergence.

## Adequacy

Model §§5.11–5.13 maps (D1) to (M1), (D2–D7) to (K3–K4, M7),
(D8–D11) to (P1, P4, L1–L2, L4), (D12) to (L3, T4) and
(D13) to (K5, K8, P0, P5–P6). The proposed comparison of inner and
outer equality also needs (P7). Check the assumptions of each instance
before composing them.

- [ ] (T1, T1′) `CDerOn.sound`, partial and total `run_triple`
  variants. Separate derivations without `eq-effect` from those
  requiring an inner equality satisfying laws and preserving effects.
  Instantiate the latter using `Std.keepsEff_teqEq`.
- [x] (T2/T3 inner regions) `Std.CEq.teqAt_std_inner` and
  `Std.CEq.teqAt_ctx_std_inner` admit `eq-effect`. The
  [pool bridge](checks.md#using-the-pool-bridge) then compares the
  full outcomes. The equation has flag `false`, excluding thread
  and lock laws. The context may be typed with any rules.
- [ ] (T2 full) The older route via `poolEqAt_std_inner_proved`
  needs effect preservation if the rules admit `eq-effect`. See the
  [later refutation](corrections.md#beyond-dc29232) of this premise
  in the revised model. `poolEqAt_std_of_thr` also requires
  the [refuted raw thread laws](#thread-laws). **Gap** Identify
  and prove sufficient premises for the full term theory.
- [ ] (T3) `CEq.ctxEq` for generated programs with holes, and
  `CCtxDer.out_eq_of_poolEqAt` for typed contexts. **Gap** Show
  context denotations are such programs. This representation question
  is separate from obtaining the observation comparison above.
- [ ] (T4) `Std.CEq.teqAt_std_inner` and `PiSafe.of_teq` cover
  read-only, deterministic and nonblocking predicates under decision
  31. **Negative** The earlier claim allowing deterministic fork
  generators fails. Fork-join also defeats unrestricted transfer of
  nonblocking. **Open** Identify suitable replacement predicates or
  restrict the equations. [Later counterexamples](corrections.md#beyond-dc29232)
  cover all three predicates in the standard pool model.
- [ ] **Gap** (T5) Prove or refute separately that nonblocking gives
  nonfaulting nonempty outcomes, determinism gives exactly one
  outcome including possible divergence, and read-only excludes
  reaching thread nodes.
- [ ] Check `Std.prog1_returns` (cell transfer), `Std.prog2_runs`
  (shared lock) and `Std.prog3_ctxEq` (elimination of a heap round
  trip). Keep their derivations, schedules and observation scopes.
- [ ] **Open** §6.4. [Completeness and theory morphisms](assertions.md#morphisms)
  for this calculus, including reflection of contextual equivalence.

## Fairness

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
- [ ] **Sketch** Define weak and strong scheduling fairness for growing
  pools. Check finite-prefix extendibility, equal faults and exits,
  inclusion of divergence, and correspondence of the proposed
  `run_fair` handler to fair infinite runs.
- [ ] **Open** Obligations for waiting loops, starvation under lock
  contention, and propagation fairness in a memory without silent
  propagation steps. Derive the stage 8 progress condition from
  independent hypotheses on scheduling and memory.
