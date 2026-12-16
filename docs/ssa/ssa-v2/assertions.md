# Assertions, heaps and parallel execution

For later proofs and changes to the open items below, see
[**current coverage**](current.md).

Neel Krishnaswami's base calculus (`lab-assertions.md`), theory (`lab-assertions-theory.md`) and proofs (`lab-assertions-proof.md`)
use the same theorem labels. The Lean guide (`lab-assertions-lean.md`) §5 records differences
between the paper judgements and the source implementation. The earlier
models below have their **own** numbering and observations.
See the [status key](README.md#reading-the-checklists).

## Heaps

See the [comparison of the heap monads and their limitations](comparisons/resources.md).

Neel Krishnaswami’s *A commutative state monad over heaps*
(`heap-monad.md`) shares nominal infrastructure with his tree
model. Silmaril supplies independent proofs of the construction,
including the partial case.

- [x] §§1, 3. The [restriction lemmas](../../../Silmaril/SSA/HeapSlice/README.md)
  `confined`, `fresh` and `apart` use infinitude of atoms
  and Krishnaswami’s least support and restriction quotient.
  Heap support includes names stored as values.
- [x] §2. The [heap slice](../../../Silmaril/SSA/HeapSlice/Thms.lean)
  has a symmetric monoidal closed structure. Maps preserve footprints.
  The tensor uses disjoint domains. `wand` uses finitely supported
  functions on compatible inputs. `adjunction` and `counit_eval`
  identify currying and evaluation. This part needs no infinite supply.
- [x] §§1–2. [Nominal cell values](../../../Silmaril/SSA/HeapSlice/README.md).
  `ValueHeap.supp_eq` counts keys and the supports of stored values.
  `pinnedFamilies` recovers the pinned heap slice. `tensorIso` uses
  dependent sum along union of disjoint footprints. `wandIso` uses
  dependent product along the first projection. `classifies` gives
  a unique characteristic map for each subobject. **Negative**
  `heap_no_fiberwise_star` excludes a binary truth-value connective
  for separating conjunction, given a location.
- [x] §§4.1–4.5. [Local computations](../guides/ssa-heap-local.md).
  In `HeapLocal.strongMonad`, `false` selects total computations
  and `true` adds a bottom at each footprint. `Out.bind_ok`
  allows any representative fresh for a support of the continuation.
  `strength_extend`, `commutative`, `symmetric` and
  `parallel_fail` cover strength, exchange and strictness at bottom.
- [x] §§5–6. `wp_iff` characterizes realization on all
  extensions of the footprint. `separate` identifies both
  global evaluation orders on extensions of the combined footprint.
  `realises_extend` needs a realizing continuation at each
  argument. `realiseK_comp` and `realiseK_injective` compare
  canonical realizers. Their identity checks the input footprint.
  General global computations need not commute.
- [x] §6. [Partial iteration](../guides/ssa-heap-local.md).
  `completeElgot` admits every loop body. Success is witnessed at
  a finite unfolding. One bottom value makes no distinction among
  faults, blocking and divergence. **Negative** `no_cartesian_strength`
  excludes even one component for the total monad.
  `PER.counterexample` refutes pointwise transitivity for the
  existential split tensor of partial equivalence relations.
- [x] §6. [Heap algebras](../guides/ssa-heap-local.md).
  The local and global constructions allow arbitrary nominal cell
  values. For either local monad, `Algebra.coforkColimit` constructs
  coequalizers. `bilinearEquiv` identifies maps out of the tensor
  algebra with separating maps linear in each input.
- [x] [Structural EEC†](../guides/ssa-higher-eec.md#structural-values-and-separate-resources).
  `Structural.resourceModel` uses Set for duplicable values and
  algebras for computations. `arrows` identifies the direct hom-set
  with Kleisli maps between bundles of values and resources.
  `doubled` assumes an iterator on the direct fragment.
- [x] §6. `Algebra.tensorAdjunction`, `Algebra.symmetric` and
  `Algebra.closed` give a symmetric monoidal closed category of
  algebras. `freeBraided` proves compatibility of the free functor.
  For the partial monad, `heapModel` supplies the iterator.
  `heap_itD` and `heap_itL` recover the same local heap loop.
  `Cell.double_twice` executes a stored procedure on an owned cell.
  **Negative** `no_total_iter` rules out such general iteration
  for the total commands with an inhabited resource interface.
- [x] §6. [Powers and copowers](../../../Silmaril/SSA/HeapLocal/Structural/Thms.lean).
  For a discrete parameter set, `structuralCopower` identifies
  the structural copower with separating tensor by free values.
  `structuralPower` uses the internal hom. `feedbackCopower`
  and `feedbackPower` exchange the constructions in the opposite
  component. [Linearity in the stoup](../guides/ssa-higher-eec.md#how-the-structural-interpretation-uses-separating-closure)
  characterizes a unique family of algebra maps (`linearRight_iff`).
  `section_apply` computes the resource action and `heapSections_reidx`
  proves compatibility with parameter substitution.
- [x] §6. [Accessibility](../guides/ssa-heap-accessible.md).
  `HeapAccessible.preservesFiltered` and `finitary` cover
  both local monads and small filtered diagrams in universe zero.
  `reaches_support` and `restriction_lifts` account for bound
  names when comparing representatives at later stages.
- [x] §6. [Local finite presentability](../guides/ssa-heap-accessible.md#presentability-of-the-base-and-the-algebras).
  `locallyFinitelyPresentable` covers every nominal slice over
  infinite atoms. With a store, `locallyFinitelyPresentableAlgebras`
  covers algebras for either local monad. The proof uses a small
  strong generator of finite tuple orbits and their free algebras.
- [ ] **Research** Extend the interpretation to contexts that
  themselves contain linear resources. The current value context
  is duplicable.

## Transformers

These are separate designs. Keep their results even where the later
tree calculus changes the semantics.

- [x] [Ideas](../../../Silmaril/SSA/AssertionIdeas/README.md)
  (`lab-assertions-ideas.md`) §§1–4. The original equation compares
  heaps in the precondition. `local_iff` tests locality on weakest
  preconditions for every postcondition. `framed_iff` characterizes
  the later equation by all framed instances of the original.
  `equation_iff_guard` needs a typing. Guarding exits alone
  loses safety (`fault_passes_guard`).
- [x] Ideas §§4.4, 6.6, 6.8. **Negative** `temporary_ne_any`
  separates allocating and freeing a location from choosing one
  arbitrarily when a frame occupies an address.
  `Allocation.separates_B_D` uses two genuine heap programs to
  refute target B with frame-sound schemas. `heap_complete`
  proves target D for infinite locations with a full predicate
  oracle and an extensionality rule testing the original precondition.
- [x] Ideas §§5.8–5.10. `simulate` allows a safe state map
  that commutes with the loop on the invariant.
  [Cell promotion](../../../Silmaril/SSA/AssertionIdeas/README.md#eliminating-a-cell)
  replaces a private cell by a block parameter through back edges
  and strictly local calls. `Promotion.promote` uses infinite
  locations and structural nonescape. It compares faults and
  finite exit outcomes. `Examples.worked` forwards a read
  across a local call. `count_promoted` checks the loop.
- [x] Ideas §5.6. **Negative** `flip_not_stable` changes a Boolean
  cell even though each call returns unit and preserves ownership.
  `spec_stable` needs safety, at least one return and preservation
  of the value and whole heap at the second call. `returnsAs_iff`
  characterizes substitution in arbitrary continuations.
- [x] Ideas §§6–7. [Targets A and C](../../../Silmaril/SSA/AssertionIdeas/README.md).
  `Abstract.targetA` fixes a pure category and assertion oracle.
  **Negative** `Flow.heap_targetC` uses exact heap guards around a
  freely varying unit action. A hidden Boolean separates validity
  from the stated guard and fix rules. `compare_iff` decides relative
  equality in **one finite interpretation**, including nested loops.
  `relative_iff_D` and `direct_iff_C` transfer typed equations
  with arbitrary exit records between λ_lab and λ_iter.
- [ ] **Research** Extend the nonescape criterion for promotion
  and compare infinite runs. The finite-interpretation decision
  procedure makes no claim of deciding validity in all models.
- [x] [Powerset](comparisons/transformers.md) §§1–5.
  A fixed pure interpretation and arbitrary predicate covers
  allow pointwise proof, with ghosts chosen before an instruction
  returns. Equations test every frame extending the precondition.
  In *ideas* the original equation tests just the precondition.
- [x] Powerset §6 (M1–M2). New
  [powerset model](../../../Silmaril/SSA/AssertionPowerset.md)
  with fault above all sets of returns. Empty returns do not record
  an independent divergence flag. Bind preserves suprema, with a
  nonempty index required on the right. `seq_bot_iff` identifies
  the safety needed for right strictness. `strongElgot` and
  `iter_eq_dagger` connect the loop to the source indexed model.
- [x] Powerset (M3–M6). `equal_iff_tests` compares already typed
  behaviors by frame tests. `equal_dagger` and `equal_simulation`
  allow nondeterminism in this finite-return semantics.
  `simulation_needs_safety` exhibits failure without safety of
  the simulation. Compare the different (M6) in [executions](#executions).
- [x] Powerset (M7–M8). For finite maps with observable, reusable
  addresses, `Heap.op_exact` and `Heap.op_commutes` cover
  primitive instructions. `regions_commute` lifts independence
  through compositional region derivations at a fixed environment,
  including loops. `Heap.alloc_free_dependent` and
  `Heap.temporary_not_exact` show why allocation versus freeing
  and exactness of sequential composition need care. These are
  distinct from (M8/M12) for nominal trees below.
- [x] [Powerset typing](../../../Silmaril/SSA/AssertionPowerset.md#derivability-on-λ_lab-terms).
  At fixed input with arbitrary predicates and semantic entailment,
  `Spec.der_iff` characterizes derivability using the largest
  derivable precondition. `typed_ssubst_iff`, `frame_free`,
  `typed_eq` and `typed_sound` cover the typing parts of
  (S1–S8) and (T1) on λ_lab terms.
- [x] [Powerset equations](../../../Silmaril/SSA/AssertionPowerset.md#equation-derivations)
  (S2–S9, T2–T3). `proves_lab` lifts λ_lab with intermediate
  typings and uniformity. `eq_remove_frame` and `proves_sound`
  apply to the pointwise calculus. **Negative** `sim_not_conservative`
  and `rewrite_not_conservative` exhibit failures of reflection
  due to simulation and the fixed value model respectively.
- [x] Powerset (C4). With extensionality, tests on every heap in
  the precondition extended by arbitrary frames suffice for **typed**
  endpoints. `complete_iff_typing` reduces general equational
  completeness to completeness of typing. **Negative** In
  `missing_contract` an empty specified precondition prevents
  typing a valid reflexive equation, even with all predicates.
- [x] Powerset (S7/C4). [Heap rules](../../../Silmaril/SSA/AssertionPowerset.md#relative-completeness-with-the-actual-four-heap-rules)
  `HeapTheory.complete_with_heap_rules` discharges the typing
  condition for the four heap operations over infinite locations.
  It uses full predicates and extensionality. `derive_law`
  needs neither the extensionality rule nor structural framing
  for the six heap laws and permitted exchanges. **Negative**
  `exchange_typing_fails` refutes typing transfer even between
  commuting abstract operations with empty footprints. The ghost
  chosen in a contract can depend on a previous result.
- [x] Powerset §§5.3, 8. `Logical.guess` uses two ordinary
  instructions to realize a state-preserving relation.
  `possible_up` characterizes the test under extra resources.
  [Ghost behaviors](../../../Silmaril/SSA/AssertionPowerset.md)
  include `assume_cannot_acquire` and `inhale_loses_identity`.
- [x] [Powerset C0–C3](comparisons/transformers.md).
  `Enumeration.not_enumerable` applies to classes containing
  the numeric finite-heap model. C1 has a complete **guarded**
  abstract presentation. **Negative** For C2, `Bit.counterexample`
  uses allocation and free to return either bit under every finite
  frame. The programs have no equation without extensionality.
  For C3, `UnitAction.not_proves` separates one call from two
  despite agreement under every implementation of the common
  empty-to-empty contract.
- [ ] **Conjecture** Powerset C1 for the original §4 rules
  requires comparing them with the guarded presentation.
  C3 with freely varying actions lacks the common contract.
  Restricted assertion syntax would require a finitary
  replacement for arbitrary covers.
- [x] Powerset §4.8. [Region exchange](../../../Silmaril/SSA/RegionExchange.md)
  admits loops in both single-exit prefixes. Each pair of
  instruction kinds across the prefixes must commute.
  Allocation and free cannot cross. Extensionality is unnecessary.
- [x] [Answers in a dominance](../../../Silmaril/SSA/AssertionSigma/README.md)
  (`lab-sigma.md`) §§1–6, 8. `covers_iff_represents` characterizes
  a relational representation on external tests.
  `internal_representation` characterizes internal Kleisli
  transformers for a presheaf dominance when output equality is
  observable. `kleisli_iff_extension` uses a coherent extension
  of global observations. `tagged_wp` and `liberal_reified`
  distinguish observing errors from collapsing all faults.
- [x] Dominance §§4–5, 7. `iterate_induction` and `indexed_run`
  interpret feedback by stagewise finite reachability.
  `elgot_monad` identifies the lifting monad when the dominance
  admits iteration. `effective_representation` needs preservation
  of covers and joint semidecidability on singleton tests.
  `observable_effective_loop` handles effective loops. **Negative**
  `TwoCells.wand_not_enumerable` uses extensions of a heap by a
  time bound to encode nonhalting.
- [ ] **Research** Extend these relative results to restricted
  assertion languages and other choices of observable truth.
  Do not assume closure of semidecidable tests under every
  increasing countable union (`enumerable_not_chainClosed`).

## Refinement

- [x] Base §§1–3, theory §0. [E1–E7, F1–F6, I0–I8 and W1–W2](comparisons/rules.md#common-language-and-assumptions).
  Assertions are equivariant families of sets with Boolean
  operations and singleton empty state. Logical witnesses have
  signature types. Fresh substitution gives inclusion.
  Entailment and purity use the model. Bare `EffAlg` only
  assumes the implications needed for soundness.
- [x] (S2–S5, S13) [Base structural rules](../guides/ssa-base-structure.md).
  `der_iff_noThen_noFrame` eliminates sequencing and frames under
  the laws of the effect order and representation of exit effects.
  `der_single` applies to all 123 rules. `der_subst` requires
  admissible substitution, preserving environment support when
  `replace` is allowed. `weaken_nameFree` admits every rule.
  `ssubst_reg`, `ssubst_lab`, `ssubst_eqReg` and `ssubst_eqLab`
  exclude `roInv` on the active stoup and `replace` in the
  inserted typing. The region effect already includes the exit.
- [x] (S4) **Negative** [Base standard read](../../../Silmaril/SSA/BaseStructure/Read/Thms.lean).
  In `SSA.BaseStructure.Read`, `region_failure` and `label_failure`
  refute unrestricted substitution even with total premises.
  The substituted region has no typing at any effect.
  `active_invariant_needed` rules out another derivation avoiding
  `roInv` on the active stoup. Compare the
  [threaded read counterexample](concurrent.md#judgements).
- [x] (S2) **Negative** [Weakening through replacement](../guides/ssa-base-structure.md).
  With a valid but weaker allocation post, adding one location
  variable preserves semantic validity (`valid_wk`). It loses
  both region and label equation derivability
  (`open_equation_underivable`, `open_label_equation_underivable`).
  `no_region_det` and `no_label_det` exclude every typing
  promising determinism, even from closed total examples.
- [x] (S2) **Restricted** With the original heap contracts and
  effect table, `Standard.producer_wk` and `producer_subst`
  preserve all four judgments if each replacement producer
  is a deterministic single-exit heap block. Its certificate
  can use all rules. There is no fixed allocation bound.
- [x] (S2) [Loops and choice](../guides/ssa-base-structure.md#loops-and-scheduler-choice).
  `Producer.heap` uses a total nonblocking derivation
  without inhale, observation, parallel composition or
  effect transfer. `code_producer` excludes the first three
  from the code and needs a total typing without `roInv`.
  `stored_weakened` recovers all four weakened judgments
  of the counterexample under the exact allocation contract.
- [x] **Proof strategy refuted** [Standard ghost producer](../guides/ssa-base-structure.md).
  `ghost_no_last_replace` excludes every final replacement
  inference after weakening. The added location would have
  to be fresh for itself. `ghost_equation` permits another
  derivation using explicit generation of a name.
- [x] (S2) [Exact allocation followed by observation](comparisons/base-preservation.md).
  `Observation.replacement_wk` preserves the inference when
  the producer observes the allocated cell and passes its
  address and contents to the exit. In the imprecise example
  `Grades.scheduler_wk` still gives total nonblocking
  typings. Determinism fails. `loose_wk` drops the effect
  bound and excludes read-only invariance.
- [x] (S2) [When a private name escapes](https://github.com/hiloopai/silmaril-lean/blob/0951e1770744817bb0a09d73e06d593abca6b0ac/docs/projects/compilers/ssa-v2/comparisons/base-escape.md).
  With `Std.specs` and the standard sequential effects,
  `Site.valid_target` proves the stronger fresh exit
  semantically, preserving the producer's totality and grade.
  `commute_iff` detects exactly when a new argument can
  collide with a witness in the **assertion**. A hidden
  witness or a producer certificate suffices for arbitrary
  nested substitutions. The escaping test needs both
  `roInv` and effect transfer, yet retypes after substitution.
- [x] (S2) **Revised rule** [Parameterized replacement](https://github.com/hiloopai/silmaril-lean/blob/a5729ba7b7bf7594369861f6b41c05b30d21d247/docs/projects/compilers/ssa-v2/comparisons/base-parameters.md).
  Check the producer at its formal parameters and both
  endpoints in the caller's context. `Checked.sound`,
  `of_base`, `weaken` and `substitute` cover all four
  judgments and preserve modes and grades. Eliminating
  this extra inference in general remains open.
- [ ] **Obligation** `weakening_iff` reduces unrestricted
  syntactic S2 to excluding an obstruction at one replacement.
  All three premises already transport. A failure requires
  a collision, no producer certificate, no stronger total
  nonblocking typing and **no** derivation of the transported
  equation, including proofs with a different last rule.
- [x] (S6–S7) `regular_iff_gen` allows the structural block
  and excludes `roInv` and the two effect-transfer rules.
  `op_generation` gives a finite cover by instruction instances.
  From regular typings, `reg_beta` and `lab_beta` preserve
  the respective effect or label type. `arr_beta` preserves the
  requested predicates. `arr_beta_exact` needs an order bound.
  `fix_beta_total` proves one total unfolding under the
  structural laws with no extra transitivity of the variant.
- [x] (S4, S7) **Restricted** [Exact heap effects](../../../Silmaril/SSA/BaseStructure/Standard/Thms.lean).
  With `HeapTypicality.effects`, allow replacement and effect
  transfer. Stoup substitution excludes `roInv` in the inserted
  typing and on the receiving active stoup. For a redex typed
  without `roInv`, `Standard.reg_beta`, `lab_beta` and
  `arr_beta` give the original mode and grade and a derived
  equation. The contract and axiom tables may vary.
- [x] (S7) [Contextual β](comparisons/base-contextual-beta.md).
  `Contract` traverses binders, ghosts and loops. In `par`
  it changes only the continuation. With structural and
  arrow bounds and reflected effect order, `contract_reg`
  and `contract_lab` contract regular typings at the
  original mode and grade. The resulting derivation need
  not be regular. On embedded λ_lab terms with standard
  heap rules, `partial_reg` and `partial_lab` cover
  contraction **and** expansion. `real_reg` and `real_lab`
  contract in either mode without `roInv`.
- [x] (S7) **Negative** `Limits.read_failure` uses a
  read-only invariant under a lambda. The contractum
  has no typing. In `Limits.no_total` an expansion
  inserts a stoup binding between a fresh name and
  an inhale. The separate inhale needs stronger room.
  Even a regular total typing of the contractum cannot
  restore totality. Partial typing and the equation survive.
- [x] (S7) [Reverse stoup β](comparisons/base-stoup-expansion.md).
  `Expansion.expand_reg` and `expand_lab` use effect
  erasure and transfer at the root. `Extract.reg` and
  `lab` use regular proofs under binders, guarding paired
  ghost commands in total mode. On embedded terms
  `Extract.real_reg` and `real_lab` retain the mode and
  grade with effect transfer but without `roInv`.
  **Negative** `Value.no_typing` defeats value-let expansion
  in both modes at an inhabited input.
- [x] **Later negative result** With active invariance and
  ghosts, [one stoup call can lose every typing](README.md#results-published-after-the-replay).
- **Later** [Total embedded β and fresh exits](https://github.com/hiloopai/silmaril-lean/blob/bbdef39fc44c01ff3ce37a1877a9b2e366cf9258/docs/projects/compilers/ssa-v2/comparisons/base-total-exits.md).
  Under the original standard heap contracts, empty table and
  standard effects, embedded λ_lab admits both directions of
  contextual stoup β even for total proofs with active `roInv`.
  `Tightening.producer` also covers an embedded replacement
  producer under the stipulated fresh exit in S2.
- [ ] **Obligation** Test rewriting inside both threads of
  `par` and the other §6.1 schemas separately.
- [x] Base §4, theory §1.9. [Equations and derived rules](comparisons/rules.md#base-equations-and-soundness).
  Equality uses both triples and fixed-frame agreement.
  `choice_iff` tests inclusion of returns and possible
  divergence. There is no congruence for base `par`.
  `dead_store` tests the suffix at every cell value
  under the same frame. `derive_variant` uses explicit
  typings for stoup contractions.
- [x] Theory §§6.1–6.3, 6.6 (S11, T1–T3). `base_sound`
  discharges the additional heap equation table on `RTm`.
  The original `Std.specs` axiom field is empty.
  `Der.sound` requires equivariance, no invention, W1,
  W2 and valid specifications and axioms. With the
  ordinary triple, probes characterize the effect tests.
  `uniform_fix_total` recovers iteration followed by
  the exit at a uniform grade.
- [x] [Base (S8–S9)](../guides/ssa-conservativity.md#the-sequential-calculus-includes-uniformity).
  `Sequential.lift` includes pure uniformity via `Der.fixSim`.
  It uses `FreePre` and `Grades`. A common sufficient frame
  allows dependent exits. **Negative** `Sequential.nonconservative`
  separates equality in the fixed value model from λ_lab derivability.
- [x] [Base (S12)](../guides/ssa-conservativity.md#sequential-deletion-and-the-reverse-order).
  `Sequential.Eliminates.sound` gives erasure and an equation
  for typed deletions. With determinate exhale, both typings and
  the soundness hypotheses, `havoc_iff` characterizes deletion
  of exhale **then** inhale before immediate return at `Q ∗ emp`
  by strict exactness. `cell_not_equal` separates the programs
  for a cell of unspecified contents. Compare the reverse order
  in [concurrent (S12)](concurrent.md#judgements).
- [x] (S8) [Standard heap at arbitrary refinements](../guides/ssa-sequential-exits.md).
  `RestrictiveExits.Sequential.lift_heap` lifts **every**
  `LEqv` from a single typing of either embedded endpoint,
  including allocation and pure uniformity. Preserve the
  precondition and all exits. The conclusion uses standard
  sequential effects. `lift_standard` states the substitution,
  order and grade laws sufficient for another effect algebra.
  `rewrite_partial` recovers a partial typing at the
  original grade. `rewrite_reg` with a second typing keeps
  its mode. Totality of one endpoint alone gives no total
  typing of the other by this argument.
- [ ] **Conjecture** Issues §§1–2. Test other specifications
  or effect algebras and erasure with general continuations.
  The [threaded S8 refutation](concurrent.md#judgements)
  uses a rule induction outside the base calculus.
- [x] [Issues §§3–4](comparisons/rules.md#base-equations-and-soundness).
  Unary fix under a stoup let preserves denotation and
  both modes. Giving inhale all state names allows
  `frame_name` to reveal an external address.
- [ ] **Research** Prove the laws of a full machine using
  the alternative policy on names.

## Executions

The (M·) entries also index the concurrent machine proofs (`concurrent/proofs-machine.md`).
Their single-frame conclusions have a different meaning from agreement
beside an environment. See the [execution proofs and counterexamples](comparisons/actions.md).

- [x] (M0) Theory §§2.1, 2.5, 3.2–3.3. Equivariance, support, avoiding
  names and outcomes modulo restriction. In the shallow assertion
  interface equivariance is a hypothesis. `Names.history`
  avoids the constructed history even along infinite paths.
- [x] (M1) §§2.2–2.4. Ordered trees, bottom, fixed-point induction and
  fusion, continuous monads and `Tree.indexedElgotFreyd`.
- [x] (M1) [Freeness on sets](../guides/ssa-resumption-model.md).
  `freeInstances` gives the unique iteration-preserving monad
  morphism interpreting the actions in a complete Elgot monad.
  `preserves_strength` covers the canonical strength. For the
  named quotient, see [(G4)](concurrent.md#segments).
- [x] (M2) §§3.1, 3.4–3.5. Compose exits, faults and divergence with
  bound names. **Negative** With unrestricted inhale, allocation followed
  by free can become observable after stoup substitution
  (`Inhale.observable`). For equivariant steps and supported
  inputs, `out_bind` uses no invention and closes exits under
  prefix binders.
- [x] (M3–M4) §§3.6–3.7. `Triple.bind`, `Triple.frame`, `Agree.bind`.
  Retain the triple for the prefix.
- [x] (M5, M5↓, M6′) §§3.8–3.10. Invariant, total variant with pure
  well-founded order and uniqueness under decrease (`Agree.dagger_unique`).
- [x] (M6) §§3.11–3.12. `SimHyp.out_eq`. Require deterministic simulation,
  or a deterministic first loop and nonblocking second loop. **Negative**
  `Choice.lost_divergence` uses a bound chosen by inhale.
  The repaired `simulate` also needs total simulation,
  invariant triples and the one-round square.
- [x] (M10–M11) §4. Invariance, sequencing, iteration and generators
  for read-only, deterministic and nonblocking effects. **Negative**
  One witness tree need not work over a disjunction or existential.
- [x] (M8, M12) §§6.4–6.5, 8.2 [Local outcomes](../../../Silmaril/SSA/LocalOutcomes/README.md).
  Under the base soundness hypotheses and (I9), `m12` gives
  nonempty outcomes for an `nb` region. Framing adds exactly the
  frame to nominal exits and preserves possible divergence.
  Determinism gives a singleton. Totality excludes divergence.
  `standard_i9` applies to valid specifications on the standard
  heap. `m8` exchanges two `nb` prefixes with separate resources
  before a common continuation. `block_diverge` separates the
  orders when a local prefix has no outcome.
- [x] **Negative** [Primitive exchange](../../../Silmaril/SSA/PrimitiveExchange/README.md).
  (I3) alone gives neither (M12) nor (M8). `i3` allows arbitrary
  supported continuations. In `tick_not_framed` adding a frame
  removes a possible exit. In `not_exchange` a loop can diverge
  before a seal, but sealing first picks a finite budget.
  The well-typed orders are fault-free. `not_derivable` rules
  out that equation in the pinned sequential calculus.
- [x] (M8) **Negative for derivability** [Two interpretations](comparisons/actions.md#m8-and-the-boundary-of-the-refutation).
  In the local machine `Exchange.holds` proves the equation
  with I9, two nonblocking grades and separately typed inputs.
  The common theory registers primitive swaps but admits a
  second interpretation where divergence separates the orders.
  `underivable` excludes every derivation in that theory.
  A richer table of signature laws may change derivability.
- [ ] **Conjecture** Does I3 suffice for semantic exchange of
  total or finitely branching nonblocking prefixes? The
  seal counterexample uses unbounded nondeterminism.
- [ ] **Research** Find a locality criterion for inhale and other
  models satisfying (W2), which excludes the proposed fractional heap.

## Ghosts

- [x] (M7) [Ghost steps and heap equations](comparisons/resources.md).
  In the fixed-frame model exhale faults on failed removal,
  observe requires a witness and inhale can block. Functionality
  and determinacy give the respective unique successes. W2
  allows total introduction to avoid forbidden names.
  `inhaleSet_supp` prevents invention of a free pointer.
- [x] (M7) **Restricted** For a precise footprint, `room_iff`
  checks for a compatible refill at every remainder.
  `discard_refill` deletes a refill followed by a weaker exhale
  with precision and room. `past_op` moves havoc past an
  independent local action, retaining the second havoc.
  `exchange_op` drops it when the step reflects compatibility.
  Read, write, choice and allocation pass this test.
  **Negative** Free can create space (`havoc_free`).
  Even idempotence fails for an imprecise part with both triples
  (`Balance.counterexample`).
- [x] (I5, I7) [Individual calls](https://github.com/hiloopai/silmaril-lean/blob/0951e1770744817bb0a09d73e06d593abca6b0ac/docs/projects/compilers/ssa-v2/comparisons/resources.md#i5-for-one-call).
  Require separate ownership of the precise part and a valid
  action precondition. With equivariance, no invention, W1
  and locality **at this input**, `exchange_local` also needs
  reflection of compatibility. With W2, `past_local` removes
  the first of two surrounding resets even for free.
  `standard_unbound` verifies the nonfresh name clause.
  **Negative** `freshness_independent` clears the allocation
  flag while preserving contracts and I9. These assumptions
  alone cannot certify arbitrary signatures' freshness flags.
- [x] [Witnesses and blocking](comparisons/resources.md#which-hypotheses-matter).
  **Negative** `Old.bind_fails` uses an equivariant step
  that can invent a free name. On the current machine
  `Choice.not_congr` and `not_observe` separate witnesses.
  `Order.not_exchange` detects a pointer removed before it
  could be observed. `room_nonblocking` characterizes
  absence of blocking for exhale and refill under equivariance
  and W2. `havoc_never_blocked` needs no precision.
  A missing part may still fault.
- [x] §5.5 (M9). [Ignoring havoc at loop entry](../../../Silmaril/SSA/FixIgnores.md).
  `fix_ignores_det` formalizes Krishnaswami’s argument.
  `fix_ignores` drops determinism: each refill of the precise
  part retains the same remainder and reset behavior. Both
  typings and the round agreement after resetting recursive exits
  are required. `entry_nb` proves semantic nonblocking even though
  the coarse effect lacks that predicate. The equation includes
  possible divergence in every frame. `HeapExample.two_rounds`
  uses the standard heap. `no_det` excludes the old premise.
- [x] **Restricted** [Derived loop rules](comparisons/resources.md#m9-and-the-rule-for-loops).
  For name-free arguments and substitution-compatible effects,
  `fix_sim` uses the original effect test. `fix_decreasing` and
  `fix_prefix` use cut typings and respectively a decreasing
  variant or an existing reset prefix. `cell_loop` derives the
  equation for a nondeterministic two-round example.
- [x] (M9) [Simulation by removal](comparisons/reset-simulation.md).
  `ResetSimulation.fix_ignores` uses a precise part whose
  removal absorbs a reset. It needs effect substitution,
  name-free argument values, deterministic removal, the two
  typings, the round equation and three cut typings.
  `fix_scoped` obtains the cuts by scoped substitution.
  `available_cancel` uses global availability. For a standard
  cell `Cell.fix_ignores` uses just the two §4.8 free
  schemas in `Cell.signature`. `Cell.schema_valid` proves
  them sound. They are additional to the empty equation
  table of `Std.specs`. Rounds may diverge or branch.
- [x] (M9) [One endpoint suffices semantically](comparisons/reset-reflection.md).
  With precision and the stated round premise,
  `ResetReflection.agreement` gives outcome agreement.
  `endpoint_iff` gives semantic equality, including both
  partial typings, exactly when either endpoint types.
  `Exit.premise_alone` refutes dropping both typings.
  `silent_stoup` derives the silent-loop case even under
  the empty standard equation table.
- [x] (M9) [Address-dependent arguments](comparisons/resources.md).
  `AddressSimulation.fix_endpoints` allows all base rules
  and name-bearing arguments with the handler, body and
  endpoint typings, the round equation, precision, effect
  substitution, deterministic removal and a derivation
  of reset absorption. `address_endpoints` specializes
  this to one mutable cell under `baseSpecs`.
  `fix_transport` supplies endpoint typings with names in the
  header argument when the typings avoid replacement and
  `roInv`. `fix_address_free` uses two validated free schemas.
  `absorption_valid` proves the semantic removal law for
  precise parts under equivariance, no invention, W1 and W2.
- [x] (M9) **Extended rule table** [Refill after removal or fresh generation](https://github.com/hiloopai/silmaril-lean/blob/0951e1770744817bb0a09d73e06d593abca6b0ac/docs/projects/compilers/ssa-v2/comparisons/resources.md#a-sound-rule-for-refilling-vacated-space).
  The vacated-space rule needs precision and room beside
  every remainder. Fresh generation needs fresh availability.
  `RefillCalculus.removal_absorbs` uses the first rule alone
  for any precise part. `fix_ignores` derives the loop equation
  in `extend Sg` with the other `fix_endpoints` premises still
  in `Sg`. The new table is sound under the original soundness
  assumptions. A smaller heap table derives six optimizations.
- [x] (M9) **Negative for uniform derivability**
  [The defined reset rule](https://github.com/hiloopai/silmaril-lean/blob/bb9e1c693751c924790f89768d8a12bc13b8d6c5/docs/projects/compilers/ssa-v2/comparisons/reset-separation.md) fails across sound
  signatures. In `ResetSeparation.counterexample`, a precise
  part is one exclusive token of unspecified color. The
  raw round, both premise terms and both loop endpoints
  have partial typings even with the empty equation table.
  To derive the premise, the signature registers **one**
  independently valid loop-free §4.7 region equation for
  the round with reset on its back edge. The loop conclusion
  is nominally valid but underivable in that signature.
  `respects` tests every original `Ref.Der` rule against
  an auxiliary clock interpretation. Changed ghost steps in
  that test distinguish divergence even through detours.
- [ ] **Conjecture** Decide admissibility for the fixed heap
  table `Std.specs`. The token example uses ghosts. It leaves open whether
  its premise can be derived with an empty equation table. The
  older `Boundary.lost_divergence` refutes generalization
  to arbitrary total idempotent maps.
- [x] §§3.10, 4.10. [Vector replacement](../../../Silmaril/SSA/VectorTypicality/README.md).
  `replace_then` uses a total nonblocking prefix, strictly exact
  input and a functional post indexed by fresh names. The
  continuation can diverge. `derive` uses the extended rule table
  and requires the original typings. See (C2) below.
- [x] (M7) [Vectors of fresh names](../../../Silmaril/SSA/FreshRefill/Thms.lean).
  `behavior` covers faults, blocking, divergence and
  restricted exits at every tuple of distinct names
  fresh for the input and whole state. With W2,
  `available_iff` tests nonblocking. `total` also
  needs the continuation under the freshness tests.
  `cancel` uses precision per witness and immediate
  removal. The suffix cannot use the witnesses or fresh
  names. These are semantic results at all finite arities.
- [x] (M7) `derive_new_inhale` needs a typing at **all**
  arguments. `cell_room` supplies the local room premise for
  total refill. Compare the [lost concurrent rules](concurrent.md#laws).

## Morphisms

- [x] Base §7, theory §7.1 (H1–H3).
  [Implementation maps](../guides/ssa-implementation-maps.md)
  substitute target regions for actions over shared sorts,
  label shapes and model. `Rules.region`, `label`, `regionEq`
  and `labelEq` transport both modes, effects and exact
  equations. Require preservation of the logical and effect
  operations, total typings at every argument and ghost
  substitution, translated axioms and commutations.
- [x] (H2) [Private representation](../guides/ssa-representation-havoc.md).
  `derivedRegion` and `derivedLabel` transfer an equation
  semantically after resetting a precise private part at each exit.
  They require separate simulations of both implementations.
  `chainEq` constructs these for a restricted chain of calls.
  `sletAfter` composes syntactic equations if the continuation
  absorbs the intermediate reset. `Cache.counterexample` separates
  raw execution from `Cache.after_havoc`.
- [x] §7.2 (H4) [Sequential reduct](../guides/ssa-implementation-maps.md).
  `region_entails_iff`, `label_entails_iff` and `represented_iff`
  compare a given machine with its reduct. Require progress of the
  implementations and, in total mode, absence of blocked branches.
  `unblocked_of_noInhale` uses primitive progress and excludes
  inhale in implementation bodies. `typed_attributes` discharges
  the read-only and determinism requirements under coverage.
- [x] (H2) **Negative** [Private cache reset](comparisons/implementations.md#equations-after-a-private-reset).
  `ImplementationReset.not_derivable` rules out transporting
  arbitrary derivations with axiom images only after havoc.
  Here the raw source axiom fails in the heap. Within the
  sound target alone, `not_congruent` shows that a total
  reader can distinguish a stale cached value before the
  final reset.
- [x] **Repair** `Recovery.cancel` uses a typed left inverse
  at the exit and raw and reset endpoint typings. `preserve`
  then transports any base derivation. `no_recovery` excludes
  this repair for the cache. With a lossy reset, check an
  absorption premise on the client (`sletAfter`).
- [x] [Concurrent atomic implementations](../../../Silmaril/SSA/ConcurrentMorphisms/README.md).
  `Reduces.replay` uses a well-founded matching of steps, with
  paired steps binding the same names. It transports all four
  observations along changing frames. `Implements.ctxLe`
  separately requires safety of both fillings. For finite paths
  with deterministic updates in every frame and the stated
  compatibility or name bounds, `reduct_action_iff` compares
  a body with its atomic interpretation when the translation
  keeps the scheduler. `Splits.ctxEq` gives closed
  contextual equality in a common runtime.
- [x] **Negative** `Gap.peer_exit` and `Gap.no_peer_exit`
  separate a completed concurrent run even when fixed-frame
  outcomes agree. The peer takes and returns a token between
  two steps of the implementation. The atomic step holds it
  throughout. Reacquisition can block in a changing frame.
- [x] (H1–H4) [Whole threaded derivations](comparisons/implementations.md).
  `Rules.preserve` covers all 116 pinned `CDer` constructors,
  including both equation flags. Fix sorts, formulas, levels
  and resource predicates. Keep scheduler and fresh actions,
  match effects, use local implementations with total contracts,
  preserve fresh-name exchange and supply exact axiom images.
  `fromReduct_term` identifies the expansion with that of the
  sequential map. `Rules.sound` interprets the target judgment.
  There is no cross-runtime pool equality conclusion.
  Atomic execution still needs a simulation.
- [ ] **Research** Allow translations between different sorts.
- [x] (C0) [Non-enumerability](../../../Silmaril/SSA/AssertionCompleteness/README.md)
  for a schematic theory with three uninterpreted symbols
  (`Schema.effective_gap`), with fixed arithmetic (`never_not_re`)
  and with standard preconditions (`Standard.derivable_not_re`).
  The last result uses the semantic premises of the pinned rules.
- [x] (C1) **Negative** [One common equation for varying models](../guides/ssa-morphism-models.md).
  `Allocation.not_C1` uses the same allocation contract
  throughout a class with fresh framed allocation, W1,
  disjoint nonempty location supports and an equivariant
  machine inventing no names. At the standard member
  the pinned typing obstruction prevents a derivation.
  `Entailments.probe_iff` tests an entailment using two
  totally typable pure jumps.
- [x] (C1) **Negative for typicality** [Fixed data and variable points-to](https://github.com/hiloopai/silmaril-lean/blob/bb9e1c693751c924790f89768d8a12bc13b8d6c5/docs/projects/compilers/ssa-morphism-cells.md).
  Both local interpretations share the pure data, scheduler
  and finite heaps on natural names. They validate the
  thirteen typed heap schemas and primitive exchange.
  In the alternative, physical zero represents no logical
  cell. An assertion can therefore admit a Boolean input
  excluded by the standard heap. `tag_separation` compares
  two totally typable pure jumps at this common contract.
  `CellRules.not_typical` refutes transfer from the standard
  member. `Pointers.not_typical` uses different data laws.
- [x] (C1) [Fixed heap class](../guides/ssa-heap-typicality.md).
  `typical` transfers validity of real regions including recursion
  with fixed finite-map heaps, data laws and singleton points-to.
  The four specified heap actions may vary. **Negative**
  `Reserved.not_typical` varies points-to even with fixed data.
  `criterion` reduces completeness to representation and
  faithfulness of the term quotient.
- [x] (C2) `HeapTypicality.complete` compares direct single-exit
  blocks on bounded owned heaps. One side must have at most one
  private name surviving in the result or heap. `normalizable_iff`
  characterizes the functional one-name form, including dangling
  pointers. `named_iff_bounded` characterizes naming the input
  by a ghost. `Examples.alloc_iff` rules out this form for two
  retained allocations.
- [x] (C2) `SSA.VectorTypicality.equation_iff` compares direct
  single-exit blocks with bounded owned input in the standard model.
  Any number of allocated names may survive. It uses arbitrary
  equivariant predicates, semantic entailment and the extended table.
  `conservative` recovers the original one-live-name fragment.
- [x] (C2) [Dispatch form](../../../Silmaril/SSA/FootprintCompleteness/README.md).
  `routed_iff` admits arbitrary finite trees of exits and bounded
  inputs in the vector table. For unbounded inputs use
  `routed_based_iff` with bounded minimal inputs and upward
  exit assertions, or `routed_cover_iff` with bounded safe
  cores and a frame compatible with the posts. For the pinned
  table, `pinned_routed_iff` and `pinned_complete` restrict
  the private names surviving in the left result and heap to at
  most one on the small inputs or cores.
- [x] (C2) On arbitrary real loop-free heap regions `bare_iff`
  characterizes **semantic validity**. `represented_sizes` gives
  a derivation for fixed real representatives **at each size**.
  `allocate_case` has two reachable exits and no bounded admissible
  basis. `tag_observable` separates equal payloads at different
  labels. `cutoff_invalid` excludes a program-only size bound.
- [x] (C2) **Negative** [One allocation](../../../Silmaril/SSA/AllocationFreshness/README.md).
  `SSA.AllocationFreshness.not_C2` refutes unrestricted
  completeness for the pinned heap rules at every effect
  algebra. The direct program and its dispatch have the same
  tree. The exit forbids any stored pointer to the allocated
  address. Operational freshness avoids the heap’s entire
  support. A derivation at that exit would have to cover all
  addresses outside the domain and a uniformly bounded set.
  The number of distinct dangling pointers is unbounded.
  Even typing fails here. `every_size` derives the same equation
  at each bound. `not_vector_C2` also excludes the extended
  table and `not_fixed_C1` excludes the fixed-heap variant.
- [x] **Reduction** [Typed C2](../../../Silmaril/SSA/TypedCompleteness/README.md)
  assumes two derivable partial typings at the requested
  refinement. `encode_iff` preserves and reflects the equation
  by packing the exit tag with its payload. In the pinned
  table `typedC2_iff_singleExit` reduces the question to a
  single outer arrow, with internal labels and stoup lets.
- [x] (C2) **Later** [All existing-cell programs](../../../Silmaril/SSA/TypedCompleteness/Existing/README.md).
  `Existing.equation_iff` proves the original criterion for
  loop-free reads, writes and frees including stoup lets.
  Common successful returns on owned heaps with the
  specified post suffice. The proof derives both typings
  and uses a bound on visited cells, without bounding
  input size. `failure_iff` reduces failure of typed C2
  to a pair at one identity-effect exit, two derivable
  partial typings and common nominal outcomes on owned
  inputs. The left term contains allocation syntactically.
- [x] (C2) [Chains of allocations](../../../Silmaril/SSA/TypedCompleteness/Chains/README.md).
  For a chain ending in a pure jump, `Chains.typing_iff`
  and `self_iff` characterize partial typing and reflexivity
  in the original table. One uniform bound on exceptions must
  work on all admitted inputs. The excepted addresses can
  change at each step. Every other address compatible with
  the heap must pass. The test also yields total typing.
  This criterion alone does not equate distinct programs.
- [x] (C2) [Universal exit post](../../../Silmaril/SSA/TypedCompleteness/Permissive/README.md).
  For real terms at the same input and exit tree,
  `Permissive.change_exits` takes an equation at any
  refinement to one where both endpoints have partial
  typings. No subtyping or loop-freedom is needed for
  this step. `typedC2_iff_freePost` reduces typed C2 to
  one identity-effect exit with the universal post.
  `based` handles blocks if every admitted heap contains
  a bounded admitted subheap and the left block has at
  most one surviving fresh name there.
- [x] (C2) [Exchange of retained allocations](../../../Silmaril/SSA/TypedCompleteness/Exchange/README.md).
  `Exchange.swap` takes two partial typings when the first
  two initializers are pure in the ambient context. Reverse
  the two continuation arguments, retain both cells and
  follow with an allocation chain and a pure return.
  `swap_iff` tests both orders by adaptive exclusion.
  `two_cells` derives the earlier vector example using
  the original table without a one-live-name bound.
- [x] (C2) [Retained chains](../../../Silmaril/SSA/TypedCompleteness/ChainEquations/README.md).
  `ChainEquations.typed_iff` compares different dependent
  chains retaining every cell, with no bound on live names.
- [x] (C2) [Reduction to exact inputs](../../../Silmaril/SSA/TypedCompleteness/Core/README.md).
  `Core.typedC2_iff_exact` reduces two-typing completeness
  to direct blocks at the universal post with at most one
  admitted heap per environment. Test safety of the left
  block and agreement on that heap. `Core.total` recovers
  a total deterministic nonblocking typing there.
  `one_iff` settles paths with at most one allocation on
  the left, even with unrestricted right-hand allocation.
- [x] (C2) [Completeness at a common contract](https://github.com/hiloopai/silmaril-lean/blob/0951e1770744817bb0a09d73e06d593abca6b0ac/Silmaril/SSA/TypedCompleteness/Complete/README.md).
  `Complete.typedC2` settles the two-typing version for **all
  real loop-free standard heap programs** in the pinned table.
  Use derivable partial typings at the same input and refined
  exits, possibly different grades. `bare_iff` needs only
  nominal outcome equality on owned inputs. `typed_iff` tests
  all frames. Reservation followed by alignment keeps private
  names in payloads and stored pointers. No heap-size or
  surviving-name bound is needed. For direct blocks an
  unrestricted post or a uniform input-size bound can
  dispense with the typing hypotheses. The validity-only
  counterexample above still applies at unrestricted sizes
  and arbitrary posts.
- [x] (C3) [Varying actions and tests](../../../Silmaril/SSA/AssertionFlowcharts/README.md).
  **Negative** `ActiveLoop.not_C3` separates a loop that acts forever
  from silent divergence when the action always has an outcome.
  `partial_not_C3` also allows partial actions with a readiness
  precondition. These refute completeness using control equations.
  The new `Divergence.tested_certificate` equates the loops using
  nonblocking partial typings with impossible exits. This is an
  additional sequential rule. `Divergence.complete` assumes a
  cover by such inputs and total read-only inputs with pure results.
- [x] (C3) With trivial assertions over **all partial interpretations**,
  `Partial.C3_iff_pure` reduces the question to pure control.
  Unconditional safety even when every action faults forces
  silence. `cut_control` derives the action-free replacement.
  See the nested control proof below.
- [x] (C3) [Fixed framed specifications](../../../Silmaril/SSA/AssertionFlowcharts/README.md).
  **Negative**
  `not_C3At` separates an effect-free exit from one preceded by
  an action specified to preserve the empty resource. Control rules
  preserve immediate return, although the framed outcomes coincide.
  `tick_discard` derives the equation by adding the pinned
  discard rule. More generally, the repair requires total,
  read-only typing and a known pure result at the single exit.
- [x] (C3) [Pure transitions](../../../Silmaril/SSA/AssertionFlowcharts/README.md#completeness-for-pure-transitions).
  For a single fix with a pure state transition and one exit,
  `PureLoop.control_iff` characterizes framed validity by
  derivability with control rules, given `PureJoin` and the
  soundness hypotheses. The exit postcondition is arbitrary.
  There is no bound on the number of silent transitions.
- [x] (C3) [Nested control](../../../Silmaril/SSA/AssertionFlowcharts/Nested/README.md).
  `Nested.C3` completes the all-partial case with trivial
  assertions, no region axioms and the three `PureEffects` laws.
  The identity grade has all three predicates, weakening preserves
  it, and its join with itself is bounded by it at every input.
  `Nested.observation_C3` uses an existing algebra satisfying
  them. In a fixed model `complete` and `complete_lab` use
  arbitrary semantic preconditions and unrestricted exits. The
  proof derives equations for nested fixes and record labels
  directly by splitting accessible and divergent inputs.
- [x] (C3) [Changing grades](../guides/ssa-morphism-grades.md).
  `Grades.C3_iff` permits changing just the designated
  identity. `partial_C3` only needs a family of grades
  satisfying the three properties above. `loop_control`
  permits differing payloads on silent projection loops.
  `stable_control` handles updates stabilizing within a
  uniform bound, even without grade laws.
- [x] (C3) **Negative** [No promising grade](https://github.com/hiloopai/silmaril-lean/blob/0951e1770744817bb0a09d73e06d593abca6b0ac/docs/projects/compilers/ssa-morphism-grades.md).
  A growing pure counter and a stationary silent loop agree
  in every interpretation. In one with a single grade making
  no promises, control derivations preserve finiteness of the
  payload orbit. `Counter.not_C3At` excludes **every** such
  derivation at the empty context and universal precondition.
  Thus quantifying over every bare `EffAlg` fails. This
  strengthens `no_direct_simulation`, which only tested the
  two simulation guards. With a different grade family
  `sparse_C3` recovers all-partial completeness.
- [x] (C4) [Nominal point tests](../guides/ssa-morphism-oracle.md).
  `eqReg_iff` and `eqLab_iff` test a whole framed input,
  value environment and a single forbidden nominal outcome.
  Include divergence. `fault_full` shows why safety must be
  checked too. With sound rules, `extReg_iff` and `extLab_iff`
  characterize a final extensionality step at derivably
  typed endpoints. The required oracle can name the whole
  state and outcome. Set inclusion need not be decidable.
- [x] (C4) **Negative** Completeness by a final step is
  equivalent to typing completeness (`complete_iff`).
  Even interleaving the new **region** step arbitrarily
  with the pinned rules fails on a closed allocation pair
  in the standard heap (`not_C4`). This holds for every
  sequential effect algebra there. No such conclusion
  follows for a larger typing language or for interleaving
  a primitive label rule. For threads see the separate
  [refutation for closed contexts](concurrent.md#adequacy).

## Parallel

Use the two-thread note (`lab-assertions-par.md`) with its original section numbering and
the machine theorems (`concurrent/proofs-machine.md`) (A1–A6).

- [x] §§1–2, 6.1–6.5. [Joining versus spawning](comparisons/parallel.md).
  The scheduler tests paired exits, possible divergence and
  reachable faults. Spawning retains a residual child.
  `par_seq_fails` refutes serialization and `par_not_congr`
  refutes congruence from equality on fixed frames.
- [x] **Negative** §§1.5, 6.2, 10.11. A [new typed reader and
  spawner](../../../Silmaril/SSA/SpawnLaws/README.md#terms-and-effects)
  give `heap_counterexample` and `not_valid_inv`. The main
  thread owns the empty part after transferring the cell.
  The unsafe continuation uses the invalid stronger postcondition.
  Derivability of the component terms does not type this composition.
- [x] §§7.1–7.4 (A1–A3). [Branch and sequence tests](comparisons/parallel.md#moving-frames).
  `runs_branch_iff` preserves the residual and both fresh
  sets. For infinite interaction require one branch with
  infinitely many marks. Rigid lines can miss a fresh move.
  `agreeNom_iff_orbits` closes edges under permutations
  fixing the initial names and matches adjacent actual states.
  Bind needs agreement after each exit. Feedback restores
  the invariant on every left back edge.
- [x] (A3b,c) **Negative even for two-way agreement**
  [A temporary RA view](comparisons/parallel.md#why-the-known-name-hypothesis-matters).
  `Unrestricted.temporary_agree` compares copying and
  immediately rejoining a view with return, when the initial
  part supports the returned names. A common continuation
  consumes another view. In `bind_failure` the environment
  can then enumerate every name outside any specified
  finite bound. The copy has reserved one of them. This
  separates infinite marked interaction. In `dagger_failure`
  safe, supported, invariant-restoring bodies agree both
  ways. The loops satisfy `AgreeNom` but fail `AgreeAlong`.
- [x] §§7.4(c,d) [Two-thread replacement](../guides/ssa-fixed-frame.md).
  `par_congr_at` tests equality on the initial combined world.
  Both alternatives need local, never-blocked invariants. The
  peer needs a persistent invariant and can block. `agree_inter`
  compares scheduler outcomes. `Token.strict` proves that
  agreement in moving frames is strictly stronger than the
  two-thread outcome tests.
- [x] §§7.5–7.6 (A4–A5). [Executable paths](../guides/ssa-merge-runs.md).
  `trace_iff` and `runs_iff` connect the room test to actual
  paths using mobility, an invariant, knowledge, freshness,
  no invention and (W1). Monotone replacement must preserve
  residual tree, part and total private names. The criteria
  distinguish all four observations and reachable faults.
- [x] **Restricted** `Atom.pool` and `Atom.inter` compare
  a two-step path with a shortcut for nonfaulting name-free
  atoms with fixed residuals, the room and support tests and
  a persistent peer. The suffix may fault or diverge.
  `write_free_pool` deletes an overwritten write before free.
  **Negative** In `refill_ne_write` a peer takes and gives
  back a cell during temporary release. Refill can exit,
  whereas atomic write stalls. This is a completed-run test.
- [x] (A5) [Equations with fresh replies](comparisons/parallel.md).
  `commute_havoc` and `havoc_past` cover an enabled,
  separate local nonblocking action, determinate ownership
  and a supported tail. Single exchange needs `NoRelease`.
  Repeated havoc absorbs even across release under W2.
  `alloc_cross_havoc` returns the fresh address. General
  shortcut replacement still requires a matching execution
  and compatible name totals.
- [x] §§8.4–8.8. [Names retained after release](../../../Silmaril/SSA/RetainedNames/README.md).
  `project_step` reads shared transfers locally. `pool_reaches`
  and `pool_exits` require local triples for **every** initial
  finite knowledge set, designated lock transfers, persistence
  of ordinary actions, no invention and (W1).
  `inter_triple_supported` admits lock families of common
  finite support under equivariance, including closed families.
  It yields a partial triple. `TwoReads.local_faults` and
  `shared_faults` detect a retained pointer in both readings.
  `merge_known` concerns the list criterion. `roundTrip_ne_ret`
  distinguishes a transfer round trip from return.
- [x] §§10.3, 10.5–6. New [two-thread laws](../../../Silmaril/SSA/SpawnLaws/README.md).
  `rename_exit` and `rename_div_iff` allow global avoidance
  under the name laws. `faults_inter_iff`, `faults_race_iff`
  and `faults_close_spawn_iff` include the fault converses.
  Here `race` stops at the right thread's return. Its exit
  includes the residual child. `close_spawn_inter` recovers full
  interleaving for a finitely supported child.
- [x] §10.4. **Negative** `inter_not_monotone` refutes prefix-order
  monotonicity in each argument. Two bottoms give a choice node.
  Replacing one by a return skips the choice and gives bottom.
  Thus Scott continuity in this order fails.
- [x] §§10.6–10.11. [Escaping children](comparisons/parallel.md#open-regions-and-limits).
  `race` stops on the right return. `race_bind` resumes
  the left residual. `seqS_assoc` compares results and
  residuals by mutual simulation. `DerS.close_triple`
  gives partial correctness after joining. **Negative**
  `choice_divergence` separates simulation from divergence
  preservation. `escape_out_ne` distinguishes open and
  closed results.
- [ ] **Research** Find a divergence-sensitive equation theory
  for a program that returns with live children.
- [x] [Open regions and iteration](../../../Silmaril/SSA/SpawnLaws/README.md#iteration-and-open-regions).
  `le_dagger` lifts scheduler simulation through least iteration
  when immediate returns match both ways. `equivalent_safe`,
  `shared_spawn` and `shared_iter` preserve safety with a
  common invariant. `choice_divergence` separates this equivalence
  from divergence-sensitive reasoning.
- [x] §10.12 (A6). Beyond `Sched.out_inter_seq`, `serial_reg`
  and `serial_lab` compare framed outcomes, including divergence,
  of first-layer `RTm` terms with their sequential images.
  They use the hypotheses of `Ref.Der.sound`, progress and
  `NoInhale`. `par_total` is a semantic rule.
- [x] §10.12 (A6) [Multiple spawns](../../../Silmaril/SSA/SpawnLaws/README.md#multiple-spawns).
  A negative `maySpawn` test gives a first-layer term by `collapse_eq`.
  `serial_structured` compares closing with `serialS` at arbitrary
  nesting depth with the model and progress hypotheses above.
  `Structured` excludes inhale and requires a negative test in
  sequence prefixes, both inputs to a join and loop bodies.
- [x] [One spawn boundary](../../../Silmaril/SSA/SpawnLaws/README.md#closing-effects-and-fork).
  `fork_terms` transfers safety to a fork and detach with a
  concrete split and known child names. `forget_detached` gives
  the tree after erasure. Nested threads retain scheduler encoding.
- [x] §10.12(c), §11.6.
  [Full local spawn calculus](../../../Silmaril/SSA/SpawnLaws/README.md#sequential-image-of-the-full-local-spawn-calculus).
  `serial_residual` permits escaping children in sequence prefixes
  and both inputs of a join. `serial_spawn` also permits spawning
  loops. Under the hypotheses of `DerS.sound`, progress, typing
  and `LocalThreads` it identifies framed outcomes **after closing**,
  including possible divergence, with those of `serialS`.
  Leaves are inhale-free. `loop_fusion` uses completion of
  the residual child as the change of loop state.
- [x] §10.11. `valid_exS_iff` gives existential preconditions
  for the open terms. `lower_region` preserves safety while
  releasing names reserved for the witness, using (W1)
  and equivariance.
- [x] **Negative** §§2.1, 6.3, 10.12.
  [Interference tests](../../../Silmaril/SSA/SpawnLaws/README.md).
  `Inhale.inter_out_ne` separates two tests equal at every
  fixed heap. The joint test beside the transfer has no outcome,
  fault or divergence. `LockOrder.parallel_blocked` exhibits
  deadlock with opposite orders on two free locks.
  `exchange_out_ne` starts with two held locks and distinguishes
  both serial orders by a terminating interleaving.
- [x] [Typed havoc/free](../../../Silmaril/SSA/SpawnLaws/README.md#typed-havoc-and-free).
  `Havoc.typed` uses the standard machine and specifications.
  `parallel_out` permits a second heap missing in the havoc-first
  order. `not_agree` refutes unrestricted serialization.
- [x] §10.12. `serial_spawn_valid_iff` transfers closed typings
  semantically, including effects and total correctness, under the
  local-thread hypotheses. `serial_open_iff` additionally requires
  **every reachable residual child** to be the return leaf.
  In `escape_out_ne` the open main thread returns with a bottom
  child. Both its closure and its image diverge.
- [ ] **Research** Translate these open terms, including escaping
  children, to the later calculus with locks.

## RA

This section concerns the pinned models and comparisons on their
terms. See the [dated source comparison](corrections.md#source-changes-of-16-december-2026)
for the later machine with faulting stale reads.

- [x] §§9.1–9.3. [Raw memory actions](comparisons/ra.md#what-a-memory-action-guarantees).
  Write may insert at a vacant later time. Matching CAS
  needs a vacant immediate successor. Fresh steps avoid
  payload support. With equal message values `read_effects`
  still refutes determinism and read-only. View fork and join
  are deterministic on owned cells modulo renaming.
- [x] §9.4(a–c). `wf_join_iff` checks cross references
  both ways. **Negative** `not_wstore_w2` refutes W2
  on arbitrary well-formed stores. **Repair** `initialized_w2`
  uses a zero message at every history. Current is per view
  (`write_other_not_current`). With one current view and
  exactly the represented histories, `raW_triple_read` through
  `raW_triple_unsync` give the heap rules and view split/merge.
- [x] [Raw tree transport](../../../Silmaril/SSA/RARawTriples/README.md).
  With current views, `heap_triple_exact` and `heap_par_exact`
  preserve exact postconditions if there is no free. The view key
  must be outside the heap domain. Parallel rules require supported
  trees and posts. With free, `heap_triple` and `heap_par` allow
  retired zero histories. `free_not_exact` demonstrates why.
- [x] §§9.3 (I4), 9.6. **Negative** [Exact store equations](comparisons/ra.md#the-six-heap-equations-at-exact-stores).
  `HeapLaws.six_fail` refutes all six after `RARawTriples.lower`
  on **one admissible current part** representing a single cell.
  Reading can change a view. Writing the same value, overwriting,
  writing before free, initializing by a second write, and freeing
  after allocation can change histories. Free here writes zero.
- [x] **Initialized counterexample** [A fixed raw schedule](comparisons/ra.md#from-one-view-and-an-empty-heap).
  `Reachable.program_reaches` starts with one view and
  empty memory. `six_reachable` witnesses the failures
  at a current part in a whole stale on another cell.
  `program_safe`, `program_values` and `program_not_refAt`
  show that omitting an unused acquire read adds reply 0.
  `peer_iff` locates the peer-view condition. The comparison
  fixes the schedule and uses no lock equivalence.
- [x] **Exact read repair** `read_iff`, `read_nom_iff` and
  `read_along_iff` require **every** readable message to
  match the payload and publish a view dominated by the
  reader’s. `read_current_iff` tests the last message.
  `read_initial` applies at an initialized cell outside
  the view keys. The one-way test for an unused read below
  needs only one quiet message.
- [x] §9.4(d–e). [Lock comparisons](comparisons/ra.md#three-lock-interfaces).
  `raLock_triple_withLock` restores fixed-domain ownership
  but changes the thread’s view key. `raLock_safe_par` gives
  step safety. `lock_values` and `spin_values` realize both
  0 and 1 for the allocating, forking standard client. Exit
  values exclude every other answer, even with a frame.
  Physical spins can add divergent executions.
- [x] `raLocks_par` and `cells_par_start` cover named lock families
  with an injective registry, determined replies and a common finite
  support bound on registered families and take/exhale arguments
  throughout the trees. `dynamicRelease_not_par` refutes dropping
  the restriction on the arguments.
- [x] §§8.7, 9.4(d) **Restricted** [Bracketed critical sections](../../../Silmaril/SSA/RALockTranslation/README.md).
  `section_iff` characterizes the local heap triple by
  a body triple restoring the lock part. When no branch
  frees a cell, `translate_registered` compiles it to a framed
  partial RA triple. `sequence` and `iteration` pass the
  *new* view key to each uniformly supported continuation.
  `parallel` restores the lock invariant beside a second
  translated thread under the registry conditions above.
  `pointer_twice` permits two escaping pointers.
- [x] [Free within bracketed sections](../../../Silmaril/SSA/RALockTranslation/README.md#composing-sections-that-free-locations).
  `translate_retired` assigns retired zero histories to
  the private owner. `parallel_initial` and
  `parallel_reacquire` realize two clients freeing private
  cells, releasing and reacquiring. Retired keys can
  prevent reuse. `handoff_store` checks adjacent fork,
  release, take and join.
- [x] §8.8 [Retaining known names](../../../Silmaril/SSA/RALockTranslation/README.md).
  For one bracketed section with a reply and private heap
  post, `tracked_at_iff` tests the incoming guard at a
  fixed known set. `tracked_one_iff` and `readings_iff`
  recover the ordinary triple by covering all such inputs.
  `pointer_known` characterizes a possible pointer alias.
  `empty_known_insufficient` refutes testing just the
  empty known set.
- [x] [Nested brackets](https://github.com/hiloopai/silmaril-lean/blob/0951e1770744817bb0a09d73e06d593abca6b0ac/Silmaril/SSA/RALockTranslation/README.md).
  `stack_iff` reduces a finite stack to a heap body with
  a separate guard per entry. For fixed-domain registered
  locks and supported body and post, `stack_exact` requires
  no free. `stack_retired` admits free and keeps retired
  keys private. Both restore every enclosing key. Its view
  may advance. `enter_retired` lets the outer key change.
  These partial triples permit repeated locks and blocking.
- [x] [Independent take and release lists](https://github.com/hiloopai/silmaril-lean/blob/a5729ba7b7bf7594369861f6b41c05b30d21d247/Silmaril/SSA/RALockTranslation/README.md#independent-acquire-and-release).
  `block_iff` needs no balance on the heap side.
  `block_exact` and `block_retired` compile static
  duplicate-free lists using supported contracts and reserved
  views. Incoming reservations plus takes must equal outgoing
  reservations plus releases, both sums disjoint. Locks can
  arrive held, remain held or be released out of stack order.
- [x] [Whole threads with branches and feedback](https://github.com/hiloopai/silmaril-lean/blob/bb9e1c693751c924790f89768d8a12bc13b8d6c5/Silmaril/SSA/RALockTranslation/README.md#branches-and-loops-across-transfers).
  `plan_thread` uses one framed §8.7 source triple.
  A plan tracks an owned reservation for each held lock at
  each boundary. Transfer order may depend on a reply and
  locks may stay held across loop edges. The registry is
  fixed. Require support of the post and heap blocks and
  uniform finite support of continuations, loop families
  and reservation predicates. Allow free with retirement.
  `plan_parallel` restores the shared lock invariant under
  the registry, support and reply premises.
- [ ] **Obligation** Extend the transfer comparison to newly
  created lock families, arbitrary ghost actions in a block
  and knowledge-dependent posts (§8.8). An unreserved
  return can fault (`release_without_view`). Exact deletion,
  deadlock freedom and equality of outcomes are separate tests.
- [x] §§9.4(e), 11.5. [One unlocked shared history](comparisons/ra.md#sharing-an-unlocked-history).
  Each thread owns a private view. The messages at the
  shared location carry permitted values and are stamped
  there. Read, write and CAS restore the invariant atomically.
  `History.threads_triple` gives a framed partial triple
  for two supported trees using these accesses and scheduler
  choice, with a finitely supported set of permitted values.
  Both threads may write. `after_write` realizes either
  message **from the same post-write state**. `pair_values`
  identifies the possible returns. There is no latest-value
  or termination guarantee.
- [ ] **Research** Couple invariants across several unlocked
  histories, including publication from one location to another.
- [x] §9.5(c,d). [Composition with the specification second](comparisons/ra.md#what-the-orders-compare).
  A reachable specification fault gives top. Fixed parallel
  comparison needs peer locality, the moving one persistence.
  `raW_inter_both` changes both slots with a common name
  bound, a well-formed split and safe specifications.
  **Negative** `shared_overwrite` hides a transient violation
  of a shared invariant from the outcome test.
- [x] §§9.5–9.6. [Exact moving-frame observations](../../../Silmaril/SSA/RAMovingFrame/README.md).
  `nominal_bind` and `nominal_dagger` preserve refinement
  beside equivariant environments respecting the name bounds.
  The loop invariant must survive each representative of every
  unframed back edge. `refines_dagger` works with a fixed frame
  and a specification triple. The exit includes the store and
  the comparison retains possible divergence.
- [x] §§9.5(e), 9.6. [RA message histories](../../../Silmaril/SSA/RAMovingFrame/README.md).
  `tracks_step` simulates actions including CAS via
  timestamp embeddings with coverage and a condition on vacant
  successors. Moving frames must be visible to the embedding.
  `eliminate_write` simulates keeping only the second of two
  consecutive writes before a supported continuation. The
  current-writer version assumes the last message was seen. Names of the deleted
  payload must occur in the location or retained payload.
  `replay_triple` and `replay_total` require postconditions
  closed under the store comparison. **Negative**
  `eliminate_not_exact` excludes this optimization under
  exact history comparison even for identical payloads.
- [x] §9.5(e). `eliminate_read_iff` characterizes elimination
  of an enabled unused read in the view order by `QuietRead`.
  Some readable message must carry a view already dominated by
  the reader. `eliminate_read_along` gives exact elimination
  with changing frames. **Negative** `allocation_counterexample`
  shows that fresh allocation can destroy downward closure.
  `downward_alloc_iff` requires every old view to dominate the
  allocator’s view published at the new key.
- [x] §§9.5(d–g), 9.6. `named_dagger` allows different histories
  between rounds for safe bodies and an invariant restored at every
  implementation back edge. Require named environments and the
  frame visibility conditions. `named_overwrite_rounds` applies
  this to successive writes. `logRefAt_pool` lifts a comparison at
  the initial whole to two safe threads, with a common name bound.
- [x] §§9.5–9.6. `eliminate_write_iff` gives the exact criterion
  for enabled **standalone** writes in the history order, under the
  payload name condition. Every legal slot must append to the
  history. A stale view can qualify if there is no intervening gap.
- [x] **Negative** `unrestricted_loop_counterexample` and
  `unrestricted_bind_counterexample` refute composition for
  the unrestricted four observations of `RefAlong`. An environment
  enumerates names after release of a view. The example uses
  no messages. `release_separates_orders` still gives the
  loop comparison for named environments.
- [x] **Later** [Maximality for supported contracts](README.md#results-published-after-the-replay).
  Separation and safety of the specification on each part
  suffice for parallel composition. Sharing a history can
  defeat replacement. The same comparison list includes
  the converse for a bracketed read tested at all view keys.
- [x] **Negative** [Overlapping peers on every store](https://github.com/hiloopai/silmaril-lean/blob/0951e1770744817bb0a09d73e06d593abca6b0ac/docs/projects/compilers/ssa-v2/comparisons/ra-order.md#if-the-comparison-holds-on-every-store).
  On supported unit-returning trees with infinite names,
  `Global.strict_bound` puts any order preserving interleaved
  contracts with individually safe peers strictly below
  fixed-frame refinement on all stores. In `global_counterexample`
  two opposite joins followed by divergence agree alone on
  every store. An overlapping peer needs one of the consumed
  view keys. Three zero views on an empty heap suffice.
- [ ] **Research** Characterize the greatest order for
  overlapping peers. The strict upper bound gives no
  intrinsic characterization.
- [x] §§9.5(a,b,g), 11.3. [Dvir, Kammar and Lahav's trace order](https://github.com/hiloopai/silmaril-lean/blob/0951e1770744817bb0a09d73e06d593abca6b0ac/docs/projects/compilers/ssa-v2/comparisons/ra-dkl.md).
  For finite decision trees of acquire reads at fixed
  locations, `abstract_iff_log` identifies inclusion of
  retroactively closed traces with log refinement at identity
  clocks on **all** compatible stores. Exact fixed or moving
  refinement implies inclusion. **Negative** `Boundary.abstract_strict`
  uses a discarded read and a stale view to refute the converse.
  `value_iff_exit` recovers possible values for a single
  transition. `Boundary.dilute_return` corrects the summary
  of Dilute. Even an environment message can be split.
- [ ] **Research** Extend the trace comparison beyond reads.
  `Boundary.interval_boundary` rules out using the same
  timestamp packing unchanged for CAS. General writes,
  shared parallel clients, allocation, faults and divergence
  still need a translation. The read-only adequacy theorem
  does not cover the full DKL language.
- [x] Fork plan (`lab-assertions-fork.md`) §§5, 7 stage 7.
  In Silmaril’s [new scheduler](../guides/ssa-ra-model-bridge.md),
  `RAModelBridge.publish_fork` copies the view and `collect_join`
  merges it. A detached child does not merge its view. Memory retains
  retired histories, and a heap-changing logical step reinitializes
  histories and views.
- [x] §9.4, **certified standard pools**. `run_certified` preserves
  the certificate and `certified_current` gives currency of pending
  live accesses. `out_eq` compares scheduler outcomes including
  divergence. `typed_correct` and `typed_total` use a closed
  standard derivation without `eq-effect`, a well-formed store,
  heap split, visible owned part and precondition. Total mode restores
  obligations and gives completion from every reachable prefix.
  `fork_join_value`, `lock_total` and `stale_read` illustrate
  the scope. See the [contract adapters](integration.md#separation-logic)
  for multiple exits and reflection. Arbitrary raw `raW` tree
  translations and named `raLocks` families above have different types.
- [x] [Typed RA rewrites](../guides/ssa-outer-soundness-ra.md).
  `OuterSoundness.RA.context` transports both equation flags to
  the certified RA scheduler. `correct` and `total` allow the
  standard effect rules. `Agreement.spin` compares private-word
  implementations after decoding, with the retry limitation below.
- [x] Stage 8. [CAS lock implementation](../guides/ssa-ra-model-bridge.md#memory-resident-spin-locks).
  `RAModelBridge.Spin.probe_machine` and `put_machine` compare
  CAS and checked release on a private Boolean history with a
  scratch view. Erasing retries gives `run_iff`, `exits_iff`
  and `faults_iff` against the RA lock table even for untyped
  pools. Release timestamps increase. An unsuccessful probe
  discards its scratch view. This leaves aliased lock and data
  words and ISA lowering outside the comparison.
  See [fairness](concurrent.md#fairness) for divergence.
  See the [memory bridges](integration.md#memory-and-races) for
  non-atomic races, fences and comparisons to SC and TSO.
