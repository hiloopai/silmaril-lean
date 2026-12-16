# Assertions, heaps and parallel execution

Neel Krishnaswami's base calculus (`lab-assertions.md`), theory (`lab-assertions-theory.md`) and proofs (`lab-assertions-proof.md`)
use the same theorem labels. The Lean guide (`lab-assertions-lean.md`) §5 records differences
between the paper judgements and the source implementation. The earlier
models below have their **own** numbering and observations.
See the [status key](README.md#reading-the-checklists).

## Heaps

Neel Krishnaswami’s *A commutative state monad over heaps*
(`heap-monad.md`) shares nominal infrastructure with his tree
model. Silmaril supplies independent proofs of the construction,
including the partial case.

- [x] §§1, 3. The [restriction lemmas](../../../../Silmaril/SSA/HeapSlice/README.md)
  `confined`, `fresh` and `apart` use infinitude of atoms
  and Krishnaswami’s least support and restriction quotient.
  Heap support includes names stored as values.
- [x] §2. The [heap slice](../../../../Silmaril/SSA/HeapSlice/Thms.lean)
  has a symmetric monoidal closed structure. Maps preserve footprints.
  The tensor uses disjoint domains. `wand` uses finitely supported
  functions on compatible inputs. `adjunction` and `counit_eval`
  identify currying and evaluation. This part needs no infinite supply.
- [ ] §2. Compare the cited convolution and truth-value descriptions
  with these constructions. See the later [subobject classifier
  and separating predicates](https://github.com/hiloopai/silmaril-lean/pull/12370).
  `heap_no_fiberwise_star` distinguishes a split over two
  footprints from a Boolean operation at one footprint.
- [x] §§4.1–4.5. [Local computations](../ssa-heap-local.md).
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
- [ ] **Open** §6. Algebra tensor and coequalizers,
  noncartesian enrichment and the interpretation of EEC†. The
  [later iteration and counterexamples](https://github.com/hiloopai/silmaril-lean/pull/12382)
  cover complete Elgot iteration for the partial monad, failure
  of Cartesian strength and failure of transitivity for a split
  tensor of partial equivalence relations. The single bottom supplies
  no separate observations of fault, blocking and divergence.

## Transformers

These are separate designs. Keep their results even where the later
tree calculus changes the semantics.

- [x] [Ideas](../../../../Silmaril/SSA/AssertionIdeas/README.md)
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
  [Cell promotion](../../../../Silmaril/SSA/AssertionIdeas/README.md#eliminating-a-cell)
  replaces a private cell by a block parameter through back edges
  and strictly local calls. `Promotion.promote` uses infinite
  locations and structural nonescape. It compares faults and
  finite exit outcomes. `Examples.worked` forwards a read
  across a local call. `count_promoted` checks the loop.
- [ ] **Sketch** Ideas §§5–7. Compare no-alias analysis and
  the three classes of models. Keep targets A and C separate
  from B and D. The later [abstract term model for A](https://github.com/hiloopai/silmaril-lean/pull/12373)
  fixes a pure category and assertion oracle. The
  [counterexample for C](https://github.com/hiloopai/silmaril-lean/pull/12386)
  tests the empty heap around a freely varying unit action.
  A hidden Boolean separates the proposed derivation rules
  from validity with exact guards. General label compilation
  and preservation of infinite runs exceed the block result.
- [ ] **Sketch** powerset (`lab-assertions-powerset.md`) §§1–5. Logical sorts and variables, ghost
  assume/choose, extensionality, refined typing, structural rules,
  congruence, fix and instructions. Track what changes from *ideas*.
- [x] Powerset §6 (M1–M2). New
  [powerset model](../../../../Silmaril/SSA/AssertionPowerset.md)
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
- [x] [Powerset typing](../../../../Silmaril/SSA/AssertionPowerset.md#derivability-on-λ_lab-terms).
  At fixed input with arbitrary predicates and semantic entailment,
  `Spec.der_iff` characterizes derivability using the largest
  derivable precondition. `typed_ssubst_iff`, `frame_free`,
  `typed_eq` and `typed_sound` cover the typing parts of
  (S1–S8) and (T1) on λ_lab terms.
- [x] [Powerset equations](../../../../Silmaril/SSA/AssertionPowerset.md#equation-derivations)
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
- [x] Powerset (S7/C4). [Heap rules](../../../../Silmaril/SSA/AssertionPowerset.md#relative-completeness-with-the-actual-four-heap-rules)
  `HeapTheory.complete_with_heap_rules` discharges the typing
  condition for the four heap operations over infinite locations.
  It uses full predicates and extensionality. `derive_law`
  needs neither the extensionality rule nor structural framing
  for the six heap laws and permitted exchanges. **Negative**
  `exchange_typing_fails` refutes typing transfer even between
  commuting abstract operations with empty footprints. The ghost
  chosen in a contract can depend on a previous result.
- [ ] Powerset §§6–8. Match the ghost operations to the syntax
  and check (C0–C3) in this setting.
  Pointwise derivability need not produce a finitary derivation
  with restricted assertion syntax.
  [Ghost behaviors](../../../../Silmaril/SSA/AssertionPowerset.md)
  include `assume_cannot_acquire` and `inhale_loses_identity`.
  The later [region exchange proof](https://github.com/hiloopai/silmaril-lean/pull/12387)
  permits loops in two single-exit prefixes before a common
  continuation. It derives exchange without extensionality
  from commutation of each pair of instructions across the
  two prefixes. Heap allocation and free cannot cross.
- [ ] **Sketch** answers in a dominance (`lab-sigma.md`) §§1–5. Ordered,
  nominal and computable truth values, lifting, `Σ^H`, transformer
  representation and duality, faults as exits, fix, open/total versus
  closed/partial correctness.
- [ ] **Open** Dominance §§6–8. Identify the induced order and equations
  in each setting. Check least-fixpoint induction and the completeness
  proposals for a specified category and polarity. The later
  [observable answers](https://github.com/hiloopai/silmaril-lean/pull/12376)
  characterize representation by relations on external tests and
  by partial maps via coherent extensions in presheaves. Compare
  computability and internal iteration separately.

## Refinement

- [ ] Base §§1–3, theory §0. Match sorts, substitutions, separation
  and entailment (E1–E7), effects (F1–F6) and state/action conditions
  to `Ref.Assn`, `Ref.Effect`, `Ref.Model`. Record where Boolean
  assertions, exact empty state and finite support are used. Source
  assertions denote equivariant families of sets. Explicit syntax,
  entailment rules and arbitrary logical sorts need separate treatment.
- [ ] Theory §§1.1–1.8 (S1–S10), §6.6 (S13). Keep well-formed shape
  even at false assertions. Check weakening, substitution, frame,
  generation, both directions of typing preservation and admissibility
  of sequencing for the **base** judgements. Label types carry effect
  predicates. The [concurrent metatheory](concurrent.md#judgements)
  concerns a different derivation family.
- [ ] Base §4, theory §1.9. Check semantic equality with safety of both
  sides, including effects, subtyping, congruence, fix, instruction axioms,
  refinement by choice and equality up to havoc. Dead-store elimination
  needs the premise at arbitrary contents of the cell under the frame.
- [ ] Theory §§6.1–6.3, 6.6 (S11, T1–T3). `Ref.Sound` defines `Der`
  and `Der.sound`. Keep equivariance, no invention of names, (W1),
  (W2), specification validity and signature-axiom validity. Instantiate
  each heap axiom for these judgements separately from the standard
  concurrent instance. Recover the older effect rules explicitly.
- [x] [Base (S8–S9)](../ssa-conservativity.md#the-sequential-calculus-includes-uniformity).
  `Sequential.lift` includes pure uniformity via `Der.fixSim`.
  It uses `FreePre` and `Grades`. A common sufficient frame
  allows dependent exits. **Negative** `Sequential.nonconservative`
  separates equality in the fixed value model from λ_lab derivability.
- [x] [Base (S12)](../ssa-conservativity.md#sequential-deletion-and-the-reverse-order).
  `Sequential.Eliminates.sound` gives erasure and an equation
  for typed deletions. With determinate exhale, both typings and
  the soundness hypotheses, `havoc_iff` characterizes deletion
  of exhale **then** inhale before immediate return at `Q ∗ emp`
  by strict exactness. `cell_not_equal` separates the programs
  for a cell of unspecified contents. Compare the reverse order
  in [concurrent (S12)](concurrent.md#judgements).
- [ ] **Open** Issues (`lab-assertions-issues.md`) §§1–2.
  Effectful substitution through read-only invariance, lifting
  at restrictive exits from endpoint typings alone and criteria
  for erasure with general continuations.
- [ ] **Open** Issues §§3–4. Compare one- and two-argument fix and
  alternative policies on names available to inhale. Keep the
  unadopted designs distinct.

## Executions

The (M·) entries also index the concurrent machine proofs (`concurrent/proofs-machine.md`).
Their single-frame conclusions have a different meaning from agreement
beside an environment.

- [ ] (M0) Theory §§2.1, 2.5, 3.2–3.3. Equivariance, support, avoiding
  names and outcomes modulo restriction. In the shallow assertion
  interface equivariance is a hypothesis.
- [ ] (M1) §§2.2–2.4. Ordered trees, bottom, fixed-point induction and
  fusion, continuous monads and `Tree.indexedElgotFreyd`.
- [x] (M1) [Freeness on sets](../ssa-resumption-model.md).
  `freeInstances` gives the unique iteration-preserving monad
  morphism interpreting the actions in a complete Elgot monad.
  `preserves_strength` covers the canonical strength. For the
  named quotient, see [(G4)](concurrent.md#segments).
- [ ] (M2) §§3.1, 3.4–3.5. Compose exits, faults and divergence with
  bound names. **Negative** With unrestricted inhale, allocation followed
  by free can become observable after stoup substitution.
- [ ] (M3–M4) §§3.6–3.7. `Triple.bind`, `Triple.frame`, `Agree.bind`.
  Retain the triple for the prefix.
- [ ] (M5, M5↓, M6′) §§3.8–3.10. Invariant, total variant with pure
  well-founded order and uniqueness under decrease (`Agree.dagger_unique`).
- [ ] (M6) §§3.11–3.12. `SimHyp.out_eq`. Require deterministic simulation,
  or a deterministic first loop and nonblocking second loop. **Negative**
  A nondeterministic bound chosen by inhale can lose divergence.
- [ ] (M10–M11) §4. Invariance, sequencing, iteration and generators
  for read-only, deterministic and nonblocking effects. **Negative**
  One witness tree need not work over a disjunction or existential.
- [x] (M8, M12) §§6.4–6.5, 8.2 [Local outcomes](../../../../Silmaril/SSA/LocalOutcomes/README.md).
  Under the base soundness hypotheses and (I9), `m12` gives
  nonempty outcomes for an `nb` region. Framing adds exactly the
  frame to nominal exits and preserves possible divergence.
  Determinism gives a singleton. Totality excludes divergence.
  `standard_i9` applies to valid specifications on the standard
  heap. `m8` exchanges two `nb` prefixes with separate resources
  before a common continuation. `block_diverge` separates the
  orders when a local prefix has no outcome.
- [ ] **Open** Syntactic derivability of (M8), sufficiency of
  (I3) alone, a locality criterion for inhale and other models
  satisfying (W2), which excludes the proposed fractional heap.

## Ghosts

- [ ] (M7) Theory §§5.1–5.4. Ghost families, steps and both kinds of
  triples (`triple_exhale`, `triple_inhale`, `triple_new`, `triple_observe`). Check determinacy of exhale, functionality of observe,
  precision of havoc, availability and room. Fresh private names must
  stay private. Test both the original and corrected claims of §0.2.
- [ ] (M7, M9) Base §§4.7–4.9, theory §§5.3–5.5. Heap allocation, read,
  write and free, ghost commutations, idempotence, absorption, passing
  havoc and ignoring a stoup. **Negative** Commuting havoc past free
  can change available space. **Open** Fix ignoring a stoup beyond the
  deterministic case, a blocking criterion for havoc, and the missing
  inhale/exhale law (theory §8.4).
- [ ] Base §§3.10, 4.10. Check refill, replacement and fresh-inhale
  in one frame. `AgreeReg.replace` uses nonblocking and a name
  representation condition. **Gap** Extend one-name statements to
  vectors. **Negative** Compare the [lost concurrent rules](concurrent.md#laws).

## Morphisms

- [x] Base §7, theory §7.1 (H1–H3).
  [Implementation maps](../ssa-implementation-maps.md)
  substitute target regions for actions over shared sorts,
  label shapes and model. `Rules.region`, `label`, `regionEq`
  and `labelEq` transport both modes, effects and exact
  equations. Require preservation of the logical and effect
  operations, total typings at every argument and ghost
  substitution, translated axioms and commutations.
- [ ] **Open** (H2) Start from axioms valid only up to
  representation havoc. `Rules.after` takes an already derived
  equation. Check changes of heap layout and sorts.
- [ ] **Hand** §7.2 (H4). Pull back model steps, check total nonblocking
  implementations and compare outcomes. Verify the locality and
  no-inhale restrictions and discharge (I3–I7). **Open** Concurrent version.
- [x] (C0) [Non-enumerability](../../../../Silmaril/SSA/AssertionCompleteness/README.md)
  for a schematic theory with three uninterpreted symbols
  (`Schema.effective_gap`), with fixed arithmetic (`never_not_re`)
  and with standard preconditions (`Standard.derivable_not_re`).
  The last result uses the semantic premises of the pinned rules.
- [ ] **Open** (C1) Validity over all models, typicality of standard
  heaps and extensions of local-state completeness to deallocation
  and preconditions. `Pointers.not_typical` distinguishes models
  with infinite data but different pointer laws. Fix the data laws
  before comparing the heap models.
- [x] (C1) [Fixed heap class](../../ssa-heap-typicality.md).
  `typical` transfers validity of real regions including recursion
  with fixed finite-map heaps, data laws and singleton points-to.
  The four specified heap actions may vary. **Negative**
  `Reserved.not_typical` varies points-to even with fixed data.
  Requiring all the extra §5.1 equations remains a separate case.
  `criterion` reduces completeness to representation and
  faithfulness of the term quotient.
- [x] (C2) `HeapTypicality.complete` compares direct single-exit
  blocks on bounded owned heaps. One side must have at most one
  private name surviving in the result or heap. `normalizable_iff`
  characterizes the functional one-name form, including dangling
  pointers. `named_iff_bounded` characterizes naming the input
  by a ghost. `Examples.alloc_iff` rules out this form for two
  retained allocations.
- [ ] **Open** (C2) Vector binders for multiple private names,
  unbounded heap size, labels with multiple exits and normal
  forms using only real heap instructions. `split_eq` handles
  alias cases and `jumps_complete` pure exits.
- [ ] **Open** (C3) Completeness for data-free loops with freely
  varying operations and tests.
  `flow_complete` handles three forms of control and
  `unguarded_nonunique` limits uniqueness by unfolding.
  Fix the pure language as well as the action arities. The
  [targets](../../../../Silmaril/SSA/AssertionCompleteness/Targets/Defs.lean)
  express the general C1–C3 questions as propositions.
- [x] (C3) [Fixed framed specifications](../../../../Silmaril/SSA/AssertionFlowcharts/README.md).
  **Negative**
  `not_C3At` separates an effect-free exit from one preceded by
  an action specified to preserve the empty resource. Control rules
  preserve immediate return, although the framed outcomes coincide.
  `tick_discard` derives the equation by adding the pinned
  discard rule. More generally, the repair requires total,
  read-only typing and a known pure result at the single exit.
- [x] (C3) [Pure transitions](../../../../Silmaril/SSA/AssertionFlowcharts/README.md#completeness-for-pure-transitions).
  For a single fix with a pure state transition and one exit,
  `PureLoop.control_iff` characterizes framed validity by
  derivability with control rules, given `PureJoin` and the
  soundness hypotheses. The exit postcondition is arbitrary.
  There is no bound on the number of silent transitions.
  Normalization of nested fixes to this grammar remains open.
- [ ] **Open** (C4) Relative completeness with extensionality and
  an expressive assertion oracle. For threads even the model class and
  reflection from contextual equivalence into pool equality are unsettled.

## Parallel

Use the two-thread note (`lab-assertions-par.md`) with its original section numbering and
the machine theorems (`concurrent/proofs-machine.md`) (A1–A6).

- [ ] §§1–2, 6.1–6.5. Compare the `par` and `spawn` readings and
  the scope of `par_seq_fails`, `par_not_congr` and `not_roInv_spawn`.
- [x] **Negative** §§1.5, 6.2, 10.11. A [new typed reader and
  spawner](../../../../Silmaril/SSA/SpawnLaws/README.md#terms-and-effects)
  give `heap_counterexample` and `not_valid_inv`. The main
  thread owns the empty part after transferring the cell.
  The unsafe continuation uses the invalid stronger postcondition.
  Derivability of the component terms does not type this composition.
- [ ] §§7.1–7.4 (A1–A3). Movability, locality, projection/reconstruction
  for two threads, `par_congr_nom`, `AgreeNom.bind` and
  `AgreeNom.dagger`. **Gap** Connect branching environments to
  sequences of frames, compare the older observations and test
  §§7.4(c,d). Keep track of which names are known.
- [ ] §§7.5–7.6 (A4–A5). Merge criterion for steps, temporary release
  of resources, ghost equations along moving frames, heap equations
  in the standard model. Connect the list criterion to runs.
- [ ] §8. Local and shared-lock machines, precise families, take/give
  and known names. `Model.Twice` and `Model.LockNames` expose hidden
  names across lock acquisitions. Check closedness for the parallel
  triple and the limits of the known-name reading (§11.1,4–5).
- [x] §§10.3, 10.5–6. New [two-thread laws](../../../../Silmaril/SSA/SpawnLaws/README.md).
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
- [ ] §§10.6–10.11. Residual child, sequencing, nested interleaving,
  simulation up to scheduler choices, safety and `DerS.sound`.
  **Negative** A choice-only infinite path can be simulated without
  preserving divergence. `spawn_ro` covers the leaf transferring
  the child. **Gap** A general equation theory for escaping children.
- [x] [Open regions and iteration](../../../../Silmaril/SSA/SpawnLaws/README.md#iteration-and-open-regions).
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
- [x] §10.12 (A6) [Multiple spawns](../../../../Silmaril/SSA/SpawnLaws/README.md#multiple-spawns).
  A negative `maySpawn` test gives a first-layer term by `collapse_eq`.
  `serial_structured` compares closing with `serialS` at arbitrary
  nesting depth with the model and progress hypotheses above.
  `Structured` excludes inhale and requires a negative test in
  sequence prefixes, both inputs to a join and loop bodies.
- [x] [One spawn boundary](../../../../Silmaril/SSA/SpawnLaws/README.md#closing-effects-and-fork).
  `fork_terms` transfers safety to a fork and detach with a
  concrete split and known child names. `forget_detached` gives
  the tree after erasure. Nested threads retain scheduler encoding.
- [x] §10.12(c), §11.6.
  [Full local spawn calculus](../../../../Silmaril/SSA/SpawnLaws/README.md#sequential-image-of-the-full-local-spawn-calculus).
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
  [Interference tests](../../../../Silmaril/SSA/SpawnLaws/README.md).
  `Inhale.inter_out_ne` separates two tests equal at every
  fixed heap. The joint test beside the transfer has no outcome,
  fault or divergence. `LockOrder.parallel_blocked` exhibits
  deadlock with opposite orders on two free locks.
  `exchange_out_ne` starts with two held locks and distinguishes
  both serial orders by a terminating interleaving.
- [ ] Compare **open** exits retaining live children and
  translation into the later fork calculus with locks.

## RA

- [ ] Parallel §§9.1–9.3. `Model.RAState`, `Model.RAStep`,
  `Model.RAMachine`. Histories, thread views, messages, reads, writes,
  CAS, allocation and view copy/merge. Check footprint, equivariance,
  locality and non-invention. `read_not_det` and `read_not_ro` are
  step counterexamples.
- [ ] §9.4(a–c). `RA.WF`, `RA.WStore`, `RA.Current`, `RA.SC` and
  `raW_triple_read` through `raW_triple_unsync`. Composition requires
  a well-formed union.
- [x] [Raw tree transport](../../../../Silmaril/SSA/RARawTriples/README.md).
  With current views, `heap_triple_exact` and `heap_par_exact`
  preserve exact postconditions if there is no free. The view key
  must be outside the heap domain. Parallel rules require supported
  trees and posts. With free, `heap_triple` and `heap_par` allow
  retired zero histories. `free_not_exact` demonstrates why.
- [ ] §9.4(d–e). `raLock_triple_withLock`, `raLock_write_read`,
  `raLock_safe_par`. Compare locks represented in memory below.
- [x] `raLocks_par` and `cells_par_start` cover named lock families
  with an injective registry, determined replies and a common finite
  support bound on registered families and take/exhale arguments
  throughout the trees. `dynamicRelease_not_par` refutes dropping
  the restriction on the arguments.
- [ ] §9.5(c,d). `Par.Refine` and `Model.RARefine` give sequencing
  and parallel monotonicity with the specification second
  (`raW_refines_bind`, `raW_par_mono`, `raW_par_mono_along`). Check
  the hypotheses on the other thread, names and locality.
- [x] §§9.5–9.6. [Exact moving-frame observations](../../../../Silmaril/SSA/RAMovingFrame/README.md).
  `nominal_bind` and `nominal_dagger` preserve refinement
  beside equivariant environments respecting the name bounds.
  The loop invariant must survive each representative of every
  unframed back edge. `refines_dagger` works with a fixed frame
  and a specification triple. The exit includes the store and
  the comparison retains possible divergence.
- [x] §§9.5(e), 9.6. [RA message histories](../../../../Silmaril/SSA/RAMovingFrame/README.md).
  `tracks_step` simulates actions including CAS via
  timestamp embeddings with coverage and a condition on vacant
  successors. Moving frames must be visible to the embedding.
  `eliminate_write` simulates keeping only the second of two
  consecutive writes before a supported continuation. The
  writer must have seen the last message. Names of the deleted
  payload must occur in the location or retained payload.
  `replay_triple` and `replay_total` require postconditions
  closed under the store comparison. **Negative**
  `eliminate_not_exact` excludes this optimization under
  exact history comparison even for identical payloads.
- [ ] **Open** §§9.5(a,b,e–g), 9.6, 11.3. Compare Dvir–Kammar–Lahav
  semantics, read elimination, composition for arbitrary
  environments and maximal precongruence. The six heap
  equations cannot be assumed in general RA.
- [x] Fork plan (`lab-assertions-fork.md`) §§5, 7 stage 7.
  In Silmaril’s [new scheduler](../../ssa-ra-model-bridge.md),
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
- [x] Stage 8. [CAS lock implementation](../../ssa-ra-model-bridge.md#memory-resident-spin-locks).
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
