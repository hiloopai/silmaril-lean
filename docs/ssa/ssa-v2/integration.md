# Connecting the calculi to Silmaril

For later proofs and changes to the open items below, see
[**current coverage**](current.md).

The following inventory includes public headers through
the [public snapshot](checks.md#additional-results). Its links identify
the statements and conditions for further comparisons. Each
describes its **own** language and observations. The [source audit](README.md)
separates ports of Neel Krishnaswami's proofs from new Silmaril work.
The [client guide](clients.md) gives runnable examples and imports.
In particular, an agreement theorem between two existing Silmaril
presentations does not establish agreement with λ_lab.

## Let family

The new [intrinsic syntax bridge](../../../Silmaril/Calculi/SSABridge/Thms.lean)
provides the following comparisons in `Silmaril.Calculi.SSABridge`.

- `toIter_subst`, `toIter_image` and `toIter_image_pure` cover
  positional syntax, typing and purity. Erased annotations can have
  multiple reconstructions. `seq_representable`, `case_representable`
  and `toParIter_denote` cover the loop-free and sequential embeddings.
- `toRegion_eval_iff`, `toRegion_fault_iff`, `toRegion_diverges_iff`
  and `toRegion_obs_iff` compare native executions. `exits_representable`
  uses a sum encoding for finite ordered exit lists. Reflection here is
  for observational equality. It leaves the comparison of equational
  theories below to be proved.
- [Equation transport](../../../Silmaril/Calculi/SSABridge/Equations/Thms.lean)
  gives `toIter_eqv` into `AbortEquiv`, and `sequenceAborts_eqv`
  into the historical theory after sequencing aborts. The
  [relational comparison](../../../Silmaril/Calculi/SSABridge/Relational/Thms.lean)
  `Relational.interp_eq_iff` reflects finite returns in the relation
  model. It cannot distinguish two computations with no returns.
- [Label lowering](../../../Silmaril/Calculi/SSABridge/Labels/Thms.lean)
  gives `labelCode_subst`, `labelCode_ssubst`, `labelCode_eqv` and
  `recordRegion_eval_iff`. The stoup substitution result is an
  equation. Repacking a record’s left-nested tags as right-nested
  tags preserves the exit number. In the
  [label model](../../../Silmaril/Calculi/SSABridge/LabelModel/Thms.lean)
  `Relational.record_interp_eq_iff` reflects equality of source
  denotations from the numbered returns at all typed inputs.
- [Parallel tree interpretation](../../../Silmaril/Calculi/SSABridge/Trees/Thms.lean)
  gives `Parallel.lower_den` for a successful lowering of an
  `SSA.Ref.RTm`. The comparison includes the scheduler and both
  result binders. The ordinary signature omits ghost instructions.
- [Assertion-bearing regions](../guides/ssa-krishnaswami-bridge.md#assertion-bearing-regions)
  extend that signature with context-indexed operations. `Parallel.compile`
  supplies a LetParIter typing derivation for **every** `SSA.Ref.RTm`.
  `compile_den`, `compile_subst` and `compile_ssubst` identify whole
  action trees. `holds_iff` preserves and reflects semantic validity
  of all four refined judgments. Assertions are predicates. Literal
  commutation with substitution can fail when the predicate captures
  the context. Dynamic forks use the separate `SSA.Ref.CTm` grammar.

| Interface | Existing evidence | Comparison to establish |
| --- | --- | --- |
| [Categories](../../../Silmaril/Semantics/Categories/Thms.lean), [Elgot](../../../Silmaril/Semantics/Elgot/Thms.lean), [monad instances](../../../Silmaril/Semantics/ElgotMonads/Thms.lean) | Premonoidal, distributive and strong Elgot Freyd interfaces. `LawfulElgotMonad` supplies iteration laws. | Identify choices of objects, products, coproducts, strength, centrality and parameterized iteration with the indexed model. |
| [ITree](../../../Silmaril/Semantics/ITreeInterpret/Thms.lean), [LetIter free trees](../../../Silmaril/SSA/Isotope/LetIter/PaperExpression/Source/FreeTree/Response/Thms.lean) | `Interpret.initial` under smallness, `source_sound` for written expressions. | Map actions and replies, bottom, silent steps and fresh names. Compare weak tree equality to agreement of runs. |
| [LetSeq and LetCase](../../projects/logic/lambda-iter-family.md), [LetCase Freyd laws](../../../Silmaril/SSA/Isotope/LetCase/Categorical/Equations/Thms.lean) | `seqCaseCoHom`, `caseIterCoHom`, `denote_equiv`, `denote_abortEquiv`. Direct case semantics needs coherence, shared tensor comparisons, central unit and pure primitives. | Restrict λ_iter to each grammar. Compare typed derivations, evaluation order and the precise equations, including initiality and abort sequencing. |
| [LetIter](../../../Silmaril/SSA/Isotope/LetIter/Thms.lean), [thesis bridge](../../../Silmaril/SSA/Isotope/Bridge/Thms.lean), [thesis models](../../../Silmaril/SSA/Thesis/Categorical/Thms.lean) | `categorical_denote_eq`, `equiv_iff`, `semantic_iff_semantic`, `uniqueHomCategorical`. The last result is initiality into algebras with the required coherence and model laws. | Map the two source effects to a specified primitive purity test and endpoint bound. Prove an interpretation square and a statement about reflection for the chosen relation. |
| [LetPar](../../../Silmaril/SSA/Isotope/LetPar/Thms.lean), [LetParCase](../../../Silmaril/SSA/Isotope/LetParCase/Thms.lean), [LetParIter](../../../Silmaril/SSA/Isotope/LetParIter/Thms.lean) | `embed_seqCase`, `embed_caseIter`, `denote_embed`, `sound` under lawful Elgot iteration and parallel pairing. [Ordered refinement](../../../Silmaril/SSA/Isotope/LetParIter/Refinement/Thms.lean) gives `staged_le_independent` with monotone composition. | Relate independent result pairing to the two-thread and fork/join presentations. Specify storage and lifetime of results, separation of resources and which schedules are visible. |
| [Brookes SC](../../../Silmaril/SSA/Isotope/BrookesLetParIter/Thms.lean), [canonical lowering](../../projects/logic/brookes-letpariter-generated-soundness.md) | `completed_sound` compares finite completed words and results. General `GeneratedSoundness.sound` takes rule proofs for its comparison relation. | Compare productive prefixes, silent divergence and blocking separately. Check the [purity guards](../../projects/logic/brookes-letpariter-obstruction.md) before using any counterexample. |
| [LambdaSSA](../../../Silmaril/SSA/Isotope/LambdaSSA/Complete/Thms.lean), [Kleisli interpretation](../../../Silmaril/SSA/Isotope/LambdaSSA/Kleisli/Thms.lean) | `Complete.eqv_iff_valid` for the strengthened exact region theory, `categoricalRegionDenote_eq` under coherence. `iterSSAIso` uses an observational quotient and a single exit. | Extend the label lowering to lexical blocks, and compare preservation and reflection for the **named equational** relation. Compare ordinary blocks and their dominance derivations separately. |
| [Equational institutions](../guides/ssa-equations.md) | New Silmaril work. `Semantics.comorphism`, `unique_extension`, `entails_iff` with a retraction, and Kleisli diagram models. | `Freyd.iter_linked_iff`, `lab_linked_iff`, `entails_C`, `entails_D` and `Lowering.entails_iff` cover the intrinsic and inherited equations. Verify each theory morphism on actual instructions and equations. |

[Ordered finite products and coproducts](../guides/ssa-indexed-products.md)
give a shared, order-sensitive encoding of field families, including the
empty and singleton cases. Use the conversion proofs when comparing
records to differently bracketed exit tags. See the
[intrinsic indexed extensions](../guides/ssa-indexed-krishnaswami.md) for
the purity restrictions on reconstruction and the
[pure MLIR comparison](../guides/mlir-ssa.md) for multi-result operations.

| New comparison | What the equality means |
| --- | --- |
| [Lexical and ordinary SSA](../guides/ssa-indexed-regions.md) | `Region.flat_region` and `Flat.region_flat` give round trips by inherited lexical equations. `Provable.graph_eq_valid_iff` compares provable classes using all small categorical backgrounds. The graph comes with its dominance derivation. |
| [Model morphisms and indexed equations](../guides/ssa-equations.md) | `Freyd.ModelIso.sat_lab` transports satisfaction by a change of representation on a fixed value category. `IndexedAmbient.entails_compile` compares consequence under the specified expansion and signature action. |
| [Indexed LambdaSSA](../guides/indexed-lambda-ssa.md) | `SCF.validateRegion_sound` checks an expansion by comparing encodings. `Exact.algebraIso` and `relationalIso` use the native LetIter interpretations. |
| [Regionless MLIR](../guides/ssa-indexed-mlir.md) | `SSA.Indexed.MLIR.valid_iff` uses **all** interpretations of uninterpreted operations. A fixed interpretation can admit more equations. |
| [Cyclic MLIR CF](../guides/mlir-ssa-cf.md) | `native_returns` identifies completed runs. `diverges_iff` compares exhaustion at every fuel with absence of a finite return. Coinductive divergence is a separate observation. |

### Finite arities and MLIR regions

Fix an ordered enumeration of the fields or alternatives. Empty,
singleton, binary and larger arities have different encodings.
The following are new Silmaril comparisons. A quotient by identical
expansion forgets spelling. A quotient retaining a typing witness
also records the intermediate types chosen by that derivation.

| Interface | Closed comparison | Boundary |
| --- | --- | --- |
| [LetSeq and LetCase](../../../Silmaril/SSA/IndexedLambdaSSA/Tiers/README.md) | Structural algebras and typed relations, with their model arrows and reducts. `Selected.class_eq_iff` retains both code and witness. The inclusions reach exact LetIter. | Successful outcomes in the relational test omit failures and divergence. |
| [Nested λSSA](../../../Silmaril/SSA/IndexedLambdaSSA/Tiers/Regions/Relational/README.md) | `returns_reduct` follows finite paths including jumps to enclosing labels. `SingleExit.structural` and `SingleExit.relational` preserve and reflect the respective LetCase tests at a singleton jump. | `sat_no_exits` accepts every equation with zero exits. Unequal unused block types can have identical returns. |
| [Flat λSSA](../guides/indexed-lambda-ssa-flat.md) | `FiniteCFG.eval_iff` preserves and reflects exit, value and state before packing, even with nondeterministic primitives. `pad_unreachable` excludes finite entry jumps to the auxiliary block inserted for zero blocks and zero exits. | An empty switch still evaluates its operand. The finite test alone does not observe effects before abort. |
| [Strict and ANF trees](../guides/ssa-indexed-strict.md) | Expansion and quotation are inverse on classes. `sat_strict` compares both translations in each model. `valid_iff` uses all small categorical models and inherited equality. | Graphs supply a dominance derivation. The bijection is on classes. On paper regions [lexical reflection](sequential.md#lexical) also identifies the independent equations. |
| [LetPar and LetParCase](../guides/ssa-indexed-parallel-lower.md) | `letParIso` and `letParCaseIso` preserve the chosen order and grouping for arbitrary binary parallel operations. `sat_permute` and `sat_regroup` transport whole computations with coherent symmetric parallel pairing. | **False without pairing laws.** The [Lean regression](../../../Silmaril/Proofs/SSA/IndexedParallel/Lower/Regression.lean) distinguishes bracketing by logging forks and permutation by logging reads. This file tests the public API. |
| [Isolated MLIR regions](../guides/ssa-indexed-mlir-regions.md) | `exits_iff` gives the packed answer at label zero for pure total single-block callbacks. `valid_emit` and `valid_target` compare **universal** validity. | **False pointwise.** `Boundary.no_reduct` rules out even choosing a suitable source reduct for every first-order target model. A call acting as identity can be distinguished inside a callback. Use the packed interpretations for pointwise comparison. |

- [x] [Written arity](../../../Silmaril/SSA/IndexedLambdaSSA/Tiers/Surface/README.md).
  **Negative** The first projection of a purported triple
  can pass binary typing on a pair of units. `Seq.Checked`
  and `Case.Checked` require a separate surface typing.
  Forgetting that extra proof is bijective on equation classes.
  It cannot cover every raw spelling.
- [x] [Isolated MLIR to λ_lab, lexical and ordinary SSA](../guides/ssa-indexed-mlir-regions-relational.md).
  `graph_agree` tests the compiled graphs in one model.
  `graph_eq_iff` characterizes provable equality of those
  graphs by **literal source block equality**. A double toggle
  separates the tests. `Linked.satisfaction` uses the
  interpreted signature reduct. `labelTreeIso` concerns
  computation regions at list exits. These results leave the
  arbitrary target reduct obstruction above intact.
  **Later**, `Form.toNative` also covers indexed extrinsic
  λSSA and LetIter on the compiled fragment, with each
  ordered input and result profile retained.
- [x] [Infinite flat executions](../guides/indexed-lambda-ssa-flat-infinite.md).
  Keep the original entry and blocks under exit relocation.
  Appended blocks are arbitrary. `Padding.path_iff`
  preserves and reflects each infinite stream of jumps,
  states and payloads. `internal_iff` and `external_iff`
  separate infinite transfers from reaching a divergent
  primitive after a finite prefix. With no targets,
  `pad_no_internal` excludes internal divergence.
  `empty_switch_iff` retains possible scrutinee divergence.
  `history_iff` compares logs of completed calls on a
  path and `invocation_iff` compares the log immediately
  before a call. The typed, capture-free packing theorem
  transports existence of divergence.
- [x] [Legal padding and packed paths](https://github.com/hiloopai/silmaril-lean/blob/0951e1770744817bb0a09d73e06d593abca6b0ac/docs/projects/compilers/indexed-lambda-ssa-flat-faults.md).
  `Padding.obs` compares two paddings in every native instruction,
  fault and divergence model. A blocked request has no reply, fault
  or primitive divergence. `classified_exit_iff` lets the client
  designate exceptional exits. `fault_iff` tests an abortive fault
  with its final state. With a typing of the padded graph and any
  number of captures, `packed_path_unique` decodes each infinite
  dispatcher stream uniquely at **completed jumps**. Faults,
  blocked requests and classified returns also correspond. No
  individual steps inside a primitive or routing code are compared.
- [x] **Negative** [Malformed targets](https://github.com/hiloopai/silmaril-lean/blob/0951e1770744817bb0a09d73e06d593abca6b0ac/docs/projects/compilers/indexed-lambda-ssa-flat-faults.md#malformed-targets-and-exception-conventions).
  From the entry, `no_invalid_exit`, `packed_decode` and
  `packed_eval_iff` exclude out-of-range exits and malformed
  dispatcher tags. Raw natural-number targets can escape at
  any offset (`raw_exit`). Without relocation, appending a block
  can turn a return into a backedge (`unshifted_not_obs`).
- [x] [Ordered MLIR effects](../guides/mlir-ssa-ordered-effects.md).
  `eval_lower` returns either results or a fault, together
  with the state reached. On acyclic code an isolated switch
  executes one arm, including when it yields zero values.
  `Exits.graph_satisfaction` compares the two explicit exits
  at an ordinary graph. `Institution.entails_iff` transports
  consequence with premises when structural wiring is fixed.
  **Negative** `empty_yields_obstruction` separates write from
  skip. `forward_validated` validates store-to-load forwarding
  on initialized MemRef. `forwarding_not_provable` separates
  unrestricted interpretations.
- [x] [Ordered MLIR feedback](../guides/mlir-ssa-ordered-loops.md).
  `candidate_iff` and `Exits.candidate_iff` compare all finite
  outcomes of grouped loops including fault state. The latter
  uses two lexical exits. `replace_body` compares activations
  on an invariant. `productive_iff` tracks infinitely many
  completed restarts. `Fill.run_fill` specifies a descending
  array write. **Negative** `Boundary.finite_eq` gives equal
  empty relations for a blocked and a productive loop.
- [x] [Ordered MLIR traces](https://github.com/hiloopai/silmaril-lean/blob/0951e1770744817bb0a09d73e06d593abca6b0ac/docs/projects/compilers/mlir-ssa-ordered-traces.md).
  `Traces.lower_iff` compares the native typed stack machine
  with the free tree of the emitted λ_iter term at any nesting
  depth. After a finite event list, distinguish a return, a tagged
  fault with updated store, a disabled request and a silent
  infinite tail. Alternatively, one execution realizes a specified
  infinite stream of requests and admitted replies.
  `lower_div_iff` uses actual infinite machine steps.
  `Traces.candidate_iff` tests an independent λ_iter program.
  `finite_of_traces` projects to finite outcomes. Its converse
  fails by `Restart.distinguished`.
- [ ] **Research** Extend these tests to capturing MLIR regions,
  arbitrary invocation policies and nested native λSSA graphs.
  The ordered MLIR test hides silent step counts and treats
  primitives as atomic relations. A tagged fault is data that a
  candidate can discard. Divergence inside a primitive and
  external exception handling need their own semantics.

### Equational theories

The choice of equations matters. [Categorical reflection](../guides/ssa-categorical-reflection.md)
documents `directAbort_valid_and_not_equiv` for historical LetIter and
`flatRequest_valid_and_arrow_ne_moved` for standard LambdaSSA. The
[LetIter categorical quotient](../../../Silmaril/SSA/Isotope/LetIter/Categorical/Equations/Thms.lean)
offers `ofTerm_eq_iff_valid` in the empty free context. For a named context
check slot visibility or use the [ambient quotient](../../../Silmaril/SSA/Isotope/LetIter/Categorical/Equations/Named/Ambient/Thms.lean).
The [writer countermodel](../../../Silmaril/SSA/Isotope/LetIter/Counterexample/Thms.lean)
also limits soundness of let-η under weaker model assumptions. In LambdaSSA
the opt-in complete relation treats instructions as effectful and strictly
extends the standard relation.

- [x] [Native equations on matching signatures](../guides/ssa-native-equations.md).
  `NativeEquations.Abort.separation` distinguishes historical
  LetIter equality from inherited λ_lab for an effectful empty
  elimination. `Entry.separation` distinguishes native
  `Region.Paper.Eqv` on moving a let across a two-label table.
  The extended native relations admit the respective equations.
  `send_iff` preserves and reflects λ_iter equality when jumping
  with the result to a fixed exit. `inherited_uniformity`
  accepts a state map equal to a syntactically pure representative.
  [Region reflection](sequential.md#lexical) settles *ssa* §5.3
  for the independent lexical rules. Agreement with extended
  native relations on general graphs is a different question.

- [x] *ssa* §5.3. [Unit instructions and a cyclic tail](../guides/ssa-native-equations.md).
  Run a finite word of unit calls, then return or loop silently.
  `Words.lexical_reflection` proves the converse for the paper
  fragment. Inherited equality and the two LetIter relations
  observe the ordered **effectful** calls and the tail.
  Native LambdaSSA observes the **entire** word.
  `lexical_iff_complete_visible` and `lexical_iff_paper_visible`
  compare after erasing unused pure calls. `request_counterexample`
  refutes uniformity for an effectful change of state using one
  request before a silent loop.
- [x] [Marked decisions](../guides/ssa-native-equations.md).
  `Decisions.lexical_reflection` and `inherited_iff_complete`
  compare the lexical and native equations for one exit, binary
  tests and a marker at each restart. `run_injective` recovers
  the ordered decision tree even without a terminating path.
- [x] [Freyd institutions](../guides/ssa-freyd-institution.md).
  `Models.equivalence` retains the λ_lab judgment index.
  Dropping it gives a retraction. `C_D_iff` characterizes the
  fixed points. `Models.dispatchEquivalence` covers a single exit.
  The [institution guide](../guides/ssa-institution-atlas.md) distinguishes
  premise-free validity, semantic consequence and derivability.
- [x] [Compiled institutions](../guides/ssa-compiled-institution.md).
  For bare code, quotient source syntax by equality of compiler
  outputs. Native LetIter typing derivations retain the erased
  annotations and recover the original term. Numbered LambdaSSA
  equations range over compiler images. `graph_image` identifies
  the graph and strict-tree images. `graph_proper` separates
  them from general trees even though `graph_represents` recovers
  every tree’s finite returns. `Inlined.institutions` uses direct
  relabelling for either presentation.
- [x] [Ordered parallel binders](../guides/ssa-indexed-parallel.md).
  `coInsIso` compares expansion classes with native LetParIter.
  `eval_letPar_reindex` and `eval_letPar_group` transport
  computations and continuation bindings in models with symmetric
  pairing. `preserves_fork_iff` reduces preservation of finite
  forks to the binary operation. These semantic identities give
  no new generators of native derivational equality.
  `sat_switch_tag` eliminates a known tag while retaining the
  payload computation. `sat_switch_eta` reconstructs a tagged value.
  `sat_par_tuple` requires every expanded field pure at bottom
  to justify serialization.
- [x] [Indexed separation judgments](../guides/ssa-indexed-concurrent.md).
  `RControl.institutionIso`, `CControl.institutionIso` and
  `CControl.equationIso` compare presentations of each judgment
  by expansion. Machine, thread effects and obligation tokens
  stay fixed. Fork still creates one child.
- [ ] Check the entire path from each sequential fragment through λ_iter,
  λ_lab and the chosen LambdaSSA relation, including inverse/composition
  laws on the admitted image and a separating example outside it.
- [ ] Check each parallel fragment's embedding and the fork-based
  interpretation on well-typed interfering programs, for the observation
  it actually preserves. Compare refinement and equality separately.

### Which models does a comparison quantify over?

The [institution atlas](../guides/ssa-institution-atlas.md) has executable
Lean examples. When applying a comparison to a compiler pass,
fix the signature map, the sentence and the model class first.

| Scope | How to check the claim |
| --- | --- |
| Generic translation | A corridor sends sentences forward and models back. `sat` compares the translated sentence with the original in the **reduct**. `entails_map` transports premises and consequence. Reflection by `entails_map_iff` requires expansions of source models. A renaming that identifies two operations can destroy a distinguishing interpretation. |
| Categorical equality | The [linked tests](../guides/ssa-equations.md) characterize premise-free validity after inlining over all small categorical models. For a fixed base, [`monadic_entails_iff`](https://github.com/hiloopai/silmaril-lean/blob/bb9e1c693751c924790f89768d8a12bc13b8d6c5/docs/projects/compilers/ssa-kleisli-image.md) covers arbitrary premises over the **representable** categorical models. Over Set, `repeated_same_theory` and `repeated_outside` show why failing representability alone cannot separate equation theories. The [later orbit test](README.md#results-published-after-the-replay) separates consequence over the same Set with countably many closed premises. [One open premise](sequential.md#categories) also suffices. |
| Separation judgments | In the [generic institution](../guides/ssa-separation-institution.md#institutional-reasoning) a signature substitution keeps the chosen resource, world and operators fixed. Its model categories are discrete. [Native adapters](../guides/ssa-institution-adapters.md) name entire terms in concrete models. Satisfying the same triple for two terms does not compare their sets of possible executions. |
| Concrete compiler images | The [MLIR comparison](#finite-arities-and-mlir-regions) exhibits universal validity without a pointwise reduct for every target. The [RA contracts](#separation-logic) require certification for the SC comparison. The [SQLite contracts](#sqlite-shared-library) cover designated calls with explicit environment hypotheses. |

## Separation logic

- [ ] Relate [assertion transport](../../../Silmaril/Logic/Separation/Thms.lean)
  (`Assertion.denote_map`) and the [parameterized logic](../../projects/logic/logic-hoare-separation.md)
  to `Ref.Assn`, entailment, framing, ghost binders and syntax of
  formulas. Supply (W1) and (W2) for the intended resource.
- [ ] Reuse [typed heap requests](../../projects/logic/letiter-heap-reindexing.md)
  and `denote_trace_equivariant`. Their handler can reuse a freed
  index and has no reply for an absent cell. Explain fresh-name
  restriction, non-invention, fault, blocking and the lifetime of
  references in the comparison.
- [ ] Map the concurrent rule premises to
  [process CSL](../../../Silmaril/Process/Mt/Csl/Thms.lean)
  (`no_fault`, `no_race`, `adequacy`), including ownership,
  invariants, atomic primitives, dynamic splitting and obligations.
  [Process adequacy](../../../Silmaril/Process/Mt/Csl/Proc/Thms.lean)
  includes a conditional `mt_adequacy_tso` with `Task.tsoSound`
  and `LocalAcc`. The [private-buffer fragment](../../../Silmaril/Process/Mt/Drf/Own/Thms.lean)
  has `mt_adequacy_tso_own` under `Disc`. Keep its synchronized-fault
  observation and [dynamic ownership](../../../Silmaril/Process/Mt/Drf/Own/Dyn/Thms.lean)
  conditions explicit.

The new [separation institution](../guides/ssa-separation-institution.md)
already proves `Process.Triple.forkJoin`, `Process.Triple.sound`,
`Mutex.critical_triple`, `Counter.lost_update` and
`Counter.locked_exits`. This is partial correctness for interleaving
with a shared invariant. Fork/join is structured and waits for two exits.

- [x] [Native contract adapters](../guides/ssa-institution-adapters.md)
  retain the source resource with `Native.sep_star`, stop tokens
  and total obligations with `thread_iff` and `total_thread_iff`.
  `Concurrent.sem_iff` interprets the selected equality for each
  flag. `soundOn` retains the law and effect premises of
  `CDerOn.sound`. `Dynamic.exits` gives a total detached-child
  example with two live locks.
- [x] `ReleaseAcquire.compiled_region` and `compiled_label` handle
  open inputs with reserved names and multiple exits. For an empty
  required name set, `runs_iff_standard` identifies an RA contract
  with standard validity **and** certification at every admissible
  start, in both modes. Total mode accounts for stuck pools.
- [x] [CAS contracts](../../../Silmaril/SSA/SeparationInstitution/ReleaseAcquire/Spin/Thms.lean)
  express total correctness using **advancing** divergence.
  `CAS.partial_iff`, `total_iff` and `institution_eq` identify
  these contracts with the lock-table contracts. For unrestricted
  divergence, see the [retry counterexample](concurrent.md#fairness).
- [x] [Whole-cell contracts](../guides/ssa-institution-adapters.md#whole-cell-memory-dialects).
  `Dialects.institution_eq` compares SC, TSO and RA with no UB,
  write/write UB or full conflict UB on conflict-free finite words.
  On canonical starts without auxiliary cells, `full_iff`
  identifies the contract on **all** words under full conflict UB
  with the SC contract without UB and `RaceFreeOn` on SC-feasible
  prefixes. `detached_runs` supplies a completed example. Total
  validity in the source leaves dialect progress to be proved.
- [x] [Pthread contracts](../../../Silmaril/SSA/PthreadCSL/README.md).
  In SSA `joinDestroy` merges complementary shares on join,
  checking the order on obligations. `scheduled_total` and
  `exits` apply to a writer and joiner. In Machine,
  `critical_triple` is a framed rule for the Sail handler.
  The direct process and byte handoff comparisons have separate
  imports. See the [later CSL guide](https://github.com/hiloopai/silmaril-lean/pull/12322)
  for the distinction between validity of both sides of an
  equation and equality of their executions.
- [x] [Implementation morphisms](assertions.md#morphisms)
  substitute typed implementations through the pinned
  binders and preserve whole derivations under the
  generator hypotheses. The threaded transport keeps a
  fixed scheduler. Lossy resets and altered schedulers
  require their own comparison of executions.

## Memory and races

The [source RA model](assertions.md#ra) is indexed by names and views.
The following comparisons are new Silmaril work. The differences in
their observations matter even for loop-free programs.

| Public interface | Existing guarantees and boundaries |
| --- | --- |
| [Sail blocks](../../../Silmaril/Machine/MemInterface/V2/Sail/BlockBridge/README.md) | `schedule_iff`, `sc_iff`, `tso_iff` compare interleaved LambdaSSA evaluations to successful finite request words. Single bytes and MFENCE. `SB.tso_allowed` and `SB.sc_forbidden` separate TSO and SC. |
| [Completing SSA blocks](../../../Silmaril/Machine/MemInterface/V2/Sail/BlockModels/README.md) | `base_iff`, `tso_to_ra`, `checked_to_conflict`, `checked_drf`. Return and final-heap projections restrict complete outcomes. Race detection can still consider incomplete prefixes. |
| [Source terms for Sail](../../../Silmaril/Courses/ConcurrentSSA/Sail/README.md) | `threads` represents each typed block with λ_iter and the native LetIter evaluator. `store_buffering` uses a concrete source term. There is no source pool in this scheduler. |
| [Sail byte RA](../../../Silmaril/Machine/MemInterface/V2/Sail/RA.md) | `RA.of_tso`, `RA.of_sc`, `RA.of_tso_prefix` keep the global word and both control endpoints. TSO starts empty. Final heaps agree after draining. `undrained_counterexample` demonstrates the need for this condition. Every ordinary store releases and every load acquires. |
| [Axiomatic x86](../../../Silmaril/Machine/MemInterface/V2/Sail/AxiomaticBridge/README.md) | `blocks_iff` compares drained TSO to candidates on **per-thread** words. `lattice_candidate` uses [inclusions](../../../Silmaril/X86/MemoryModel/Lattice/Thms.lean) into axiomatic RA and plain catch-fire. Within a thread, overlapping footprints must coincide for this comparison. Lattice RA ignores fence synchronization. |
| [Sail race UB](../../../Silmaril/Machine/MemInterface/V2/Sail/RaceUB.md) | `detects_iff`, `sc_fault_iff`, `runs_iff_of_no_fault`. A reachable first racing request admits every observation from the given initial state. Choose read/write plus write/write or just write/write conflicts. Plain accesses do not synchronize. The optional protocol supplies spawn/join and mutex edges. |
| [Nominal RA](../../../Silmaril/Machine/MemInterface/V2/Sail/NominalRA/README.md) | `of_ra`, `of_tso` and `of_sc` realize Sail words in Krishnaswami’s machine for reserved addresses and thread names. Forward simulation of finite successful one-byte loads and stores with a drained TSO endpoint. |
| [Sail race policies](../../../Silmaril/Machine/MemInterface/V2/Sail/RaceLadder.md) | `ladder` compares write/write UB on each of SC, TSO and RA. Full conflict UB is common to the three bases. For the separate [whole-cell dialect](../../../Silmaril/SSA/MemoryDialects/Thms.lean), see `ww_tso_le_ra`, `full_ra_iff`, `Owns.raceFree` and the separation triples. |
| [Sail and the SSA dialect](../../../Silmaril/Machine/MemInterface/V2/Sail/DialectBridge.md) | `runs_iff` and `block_iff` compare common successful byte words at mapped non-atomic cells. RA reflection is fence-free. `fence_gap` separates the two RA interpretations of MFENCE. For full conflict UB, check coverage and receptivity of control. |
| [Source pool as Sail control](../../../Silmaril/Machine/MemInterface/V2/Sail/SchedulerRA.md) | `SchedulerRA.runs`, `correct_iff` and `exit_post` lift finite data turns to the actual RA scheduler. Correctness of the source gives SC, drained TSO and RA agreement on ordinary one-byte loads and stores. Source completion can leave that fragment. |
| [Typed pools and whole cells](../guides/ssa-typed-memory.md) | `derived_region`, `derived_label` and `derived_total` accept standard derivations. `Sound.program` uses SC prefix race freedom. `Sound.owned` uses a single-word certificate. Free writes a tombstone and disallows address reuse. Auxiliary CAS uses reserved cells. The schedule omits ghost steps. |
| [Mixed synchronization requests](../../../Silmaril/Machine/MemInterface/V2/Sail/ExtensionSimulation/README.md) | `ww_ladder`, `conflict_iff` and `drf_iff` cover mutex, futex, atomic word and combined clients. TSO to RA requires reservation for futex clients or separation for atomic and combined clients. The examples separate unrestricted waiting and updating. These interpretations have their own protocols. |
| [Brookes RA](../../../Silmaril/Semantics/BrookesRA/Coverage.md) | Rational intervals, RMWs, fork/join views and closure of traces. Review the failed closure and unit laws before using this as a monad. |
| [Isotope undefined behavior](../guides/ssa-ub.md) | Free addition of UB primitives and ordered axioms, literal-unit typed bridges, operational and selected-exit observations. Compiler refinement places the target below the source. |

- [ ] Relate source heaps, allocation, names, thread views, SC-current
  states and CAS to a typed byte layout. Prove preservation of reads,
  updates and released views beyond the one-byte simulation. Address
  overlap, fresh allocation and the converse direction explicitly. Test two readers, publication, fences and RMW.
- [x] [Mixed Sail scheduler](../../../Silmaril/Machine/MemInterface/V2/Sail/MixedScheduler/README.md).
  `checked_iff` retains a finite word, control endpoints
  and final bytes across SC, synchronized RA and a TSO profile
  draining at synchronization and at the end. `runs` gives
  a pinned and a bridge pool path. Require reserved names,
  matching numeric bytes and live accesses or source fault
  freedom. The word admits one-shot spawn, finish, join
  and owner-checked mutex operations.
- [x] **Race freedom** `no_fault` uses exclusive permission
  for every byte of every offer and transfers along successful
  synchronization edges. `mutex_no_fault` uses a proved
  protecting-mutex discipline. Both conflict policies pass.
  `locking_runs` exhibits both orders of the standard reader
  and writer. Allocation and free surround the word.
  `bad_lock` distinguishes blocking from fault.
- [x] [Infinite Sail schedules](../../../Silmaril/Machine/MemInterface/V2/Sail/InfiniteScheduler/README.md).
  `cuts_iff` needs compatible cuts of a *single* stream.
  `replay` links ticks under the memory and name conditions
  above. Removing finish acknowledgements leaves infinitely
  many source turns. `bottom_obstruction` refutes the
  converse from source divergence. An infinite computation
  can take place within one turn.
- [x] **Program-wide race checks** With one protecting
  mutex and the reserved-root discipline, `program_drf`
  proves permission even at tentative offers. `prog2_drf`
  checks the actual fork branches after allocation.
  `prog2_no_infinite` uses source totality on every base.
  The distinct recursive writers of `workers_run` are
  race-free on all schedules and diverge on one.
  `workers_stamps` tracks distinct messages in that RA
  stream. Comparing via SC can change timestamps.
- [x] [Typed Sail and the later RAV scheduler](https://github.com/hiloopai/silmaril-lean/blob/a5729ba7b7bf7594369861f6b41c05b30d21d247/Silmaril/Machine/MemInterface/V2/Sail/RAVScheduler/README.md).
  Fix the names, live threads, installed mutex and byte map.
  `Closed` checks the source syntax, `Ready` guards offers
  and `Aligned` requires whole-heap currency at the free
  mutex or its holder. `reflect_stream` reflects a concrete
  stream, `exits_iff` compares returns and `no_faults`
  excludes reachable RAV faults. `diverges_iff` additionally
  needs live, productive points to exclude finish ticks and
  bottom. Finite TSO drains and infinite cuts include pending
  writes. Compare slots, replies and erased bytes. RAV deletes
  overwritten messages. **Negative** `stale_mutex` and
  `naked_fault` show why DRF alone and initial currency
  alone each fail. Fork, allocation, ghosts and new locks
  are outside this fixed control fragment.
- [x] [Plain payloads and the three-state futex lock](https://github.com/hiloopai/silmaril-lean/blob/a5729ba7b7bf7594369861f6b41c05b30d21d247/Silmaril/Machine/MemInterface/V2/Sail/FutexDRF/README.md).
  Start unheld. A control invariant guards every ordinary
  offer, even a tentative reply, reserves the whole word
  and follows the lock call protocol. `no_fault` excludes
  reachable races. `replay` matches even undrained prefixes.
  `checked_iff` compares finite mixed words, control and
  final partial heaps with SC under both policies and all
  three bases. TSO final observations require drainage.
  A disabled word read and a visible wait mismatch differ.
- [ ] **Comparison** Generate a permitted execution from
  arbitrary CSL-typed code. Source completion can leave
  the byte fragment, which excludes allocation and free.
  Source safety alone does not certify control offers.
  The [private CAS implementation](../guides/ssa-ra-model-bridge.md)
  and the later history machine have different state spaces.
- [x] For standalone requests,
  [`RaceUB.of_ra`](../../../Silmaril/Machine/MemInterface/V2/Sail/RaceUB/RA/Thms.lean)
  completes **SC ⊆ drained TSO ⊆ RA ⊆ conflict-UB**.
  `Protocol.ra_iff_sc_of_no_fault` gives DRF–SC for explicit
  synchronization. [`ra_not_subset_sc_ww`](../../../Silmaril/Machine/MemInterface/V2/Sail/RaceUB/StoreBuffering/Thms.lean)
  refutes the last inclusion with writes-only UB over SC.
- **Later** [Finite mixed clients and missing bytes](https://github.com/hiloopai/silmaril-lean/blob/bbdef39fc44c01ff3ce37a1877a9b2e366cf9258/Silmaril/Machine/MemInterface/V2/Sail/FutexDRF/Limits/README.md).
  A load, word operation or wait comparison using an initially
  absent byte needs an earlier plain store covering it (even
  in an undrained prefix). Wake tests only the key.
  `hole_checked_iff` distinguishes a raw error from an
  infeasible success offer. Two graphs agree on all actual
  prefixes, all clean. Only one admits a tentative overlapping
  load that triggers full conflict UB. `alias_gap` allows a
  stale RA read of the low byte of the CAS word even without
  a plain-data race. Excluding overlapping stores alone
  cannot establish DRF–SC or the corresponding race ladder.
- [x] **Transfer of ownership and publication.**
  [Range ownership](https://github.com/hiloopai/silmaril-lean/blob/bb9e1c693751c924790f89768d8a12bc13b8d6c5/Silmaril/Machine/MemInterface/V2/Sail/RangeOwnership/README.md)
  derives exclusive byte permissions and DRF from partial
  standard region or label typings with admissible starts,
  matching bytes, a static lock vocabulary and the raw
  one-byte protocol. Permissions can move on fork, join,
  acquire and release. The [futex projection](https://github.com/hiloopai/silmaril-lean/blob/bb9e1c693751c924790f89768d8a12bc13b8d6c5/Silmaril/Machine/MemInterface/V2/Sail/FutexDRF/Projection/README.md)
  refines a nonrecursive mutex in one direction, hiding
  implementation steps and masking the four lock bytes.
  It also tracks publication of the other bytes.
- [ ] Extend permission generation beyond those adapters
  or provide a weaker race-free discipline. For split byte ranges,
  [`nonalias` and `patch_frame`](../../../Silmaril/SSA/RangeCSL/README.md)
  provide local disjointness and update lemmas. Supply progress, liveness
  or [fairness](concurrent.md#fairness) hypotheses separately.
- [x] [Sail bulk operations](../../../Silmaril/Machine/MemInterface/V2/Sail/RangeCSL/README.md).
  `port_rule`, `ssa_rule` and `sc_rule` compare an admitted call
  and its isolated loop. Require full destination and positive
  source shares, agreement with memory and the policy check.
  Overlap is allowed for move. `stable` covers finite sequences
  of calls owned by the complement, rechecking the policy each time.
- [x] [Combined Sail handlers](../../../Silmaril/Machine/MemInterface/V2/Sail/ResourceMix/README.md).
  For protected bulk calls `CSL.triple`, `ssa_iff` and `sc_replay`
  relate the framed handler, typed dialect and isolated SC loop.
  `Calloc.lower_eq` matches allocation followed by guarded zero
  fill at the endpoint with the monitor, mask and generation
  conditions. Individual call events remain visible.
- [x] [Weak-memory bulk loops](../../../Silmaril/Machine/MemInterface/V2/Sail/BulkWeak/README.md).
  Peer reads and writes must avoid both spans throughout the loop.
  `tso_returns` compares the issuer’s overlay and excludes
  pending peer writes on protected bytes. `tso_drained`
  compares shared memory with an empty issuer buffer at both
  endpoints. `ra_returns` compares latest writes when the
  issuer has seen them on entry. These are endpoint comparisons.
- [ ] Interpret UB and refinement at the level of terms and contexts.
  Check prefix composition after a race, unselected branches, loops
  without returns, and maps of signatures. Preserve the differences
  between fault, undefined behavior, blocking and divergence.

## SQLite shared library

A dialect of `libsqlite3.so` is an application of the calculi. Specify
the **ELF image** and the **typed instruction signature** independently.
An instruction interpreting a library call can be tested against an
abstract specification without having proved its linked implementation.
Use the [SQLite proof inventory](../../projects/databases/sqlite-linux-e2e-audit.md)
and [function bags](../../projects/compilers/function-bags.md) for the existing boundary.

The new [call dialect](../../projects/databases/sqlite-ssa-calls.md)
in `Silmaril.SSA.SQLite.CallsABI` has `iterSig`, `Site.app`,
`check_spec`, `lower_let_inline` and `frames_bind`. It admits fixed
signatures with up to six register arguments. A contract and a
successful lowering are required for the inlining result. A frame
on the final state does not exclude transient writes. For mixed
instruction streams compare the [Sail API extension](../../../Silmaril/Machine/MemInterface/V2/Sail/Extension/README.md)
and its premises for hiding calls.

Other public interfaces use different input evidence.

| Interface | What still needs checking at composition |
| --- | --- |
| [Simple profiles](../../../Silmaril/SSA/SimpleProfiles/Thms.lean) | Interpret typed effect trees, discharge memory and call preconditions and connect each body to the released ABI. |
| [MachineIR](../../../Silmaril/Machine/MachineIR/Thms.lean) | `validate_sound` and `run_sound` concern checked instruction slices and interpreter runs. Show fetched bytes, legal decode boundaries, selected functional entry and exit behavior. |
| [Integer summaries](../../../Silmaril/Machine/SQLiteInt/Thms.lean) and [SIMD summaries](../../../Silmaril/Machine/SQLiteSIMD/Thms.lean) | `summarize_sound` requires success on the given operation. A static classification of sites alone cannot establish control flow, termination, concurrent observations or semantic correctness of an entire function. |

### What the counts measure

The GCC `-O2` x86-64 SysV LP64 image has SHA-256
`fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8`.
The [image receipt and dispatcher](../../../tools/sqlite-machine-ir/README.md)
report **215,082 instruction sites** with a symbolic translation across
the BIR, integer, SIMD and scalar floating-point lanes. This is a
decoder sweep. A function theorem needs a path through fetched slices,
with the required memory and ABI hypotheses.

| Evidence | Scope of the indicated comparison |
| --- | --- |
| [Nominal call sites](../../projects/databases/sqlite-ssa-calls.md) | `check_erased`, `erase_bind` and `member_within` keep call identities and checked LP64 layouts until erasure. The caller supplies live objects, type and permissions. |
| [Clang LLVM fixtures](../../projects/databases/sqlite-llvm-lifting.md) | The shared scalar compiler handles 18 of 19 definitions. `Views.catalog_translated` covers all 19 in typed and void-pointer views by adding the AND request for `sqlite3MemRoundup`. `roundup_tree` verifies its pure expansion. Four nominal profiles have comparisons under shared live-object assumptions. The LLVM and GCC compilations are independent. |
| [Typed machine entries](../../../Silmaril/Machine/MachineIR/Typed/Thms.lean) | `version_views`, `length_views` and `size_views` compare x86, nominal SSA, LLVM and MLIR returns at the indicated code, layout, ABI and memory assumptions. `enter_views` compares an open foreign call at the PLT, preserving the lock event. |
| [Ordered MLIR](../../projects/databases/sqlite-mlir.md) | `ImportLLVM.catalog_coverage` checks all 19 permission tests. `translate_correct` needs defined execution at the input. `roundup_needs_guard` exhibits a spurious return after signed overflow if that guard is dropped. |
| [MLIR machine proofs](../../../Silmaril/Machine/MachineIR/MLIRSQLite/Thms.lean) | `version_return`, `length_return` and `size_return` reach return on the stated code and memory assumptions. `mutex_at_plt` ends at a foreign transfer. Keep separate the two mapped-image comparisons in the LLVM guide. |
| [C2, LLVM and fetched x86](../../projects/databases/sqlite-c-lifting.md) | 11 C definitions have LLVM comparisons. Three returning leaves and one call boundary have fetched x86 comparisons. These overlap the preceding rows. |
| [Status query in CSL](../../../Silmaril/SSA/SQLiteCSL/README.md) | `status_fields` uses a selected initialized mutex and whole-word slots. This client models SQLite **3.50.4** at a valid opcode. It has no machine-code or ABI comparison with the 3.54.1 image. |
| [Sail mutex](../../../Silmaril/Machine/SQLiteCSL/Mutex/Thms.lean) | `query` and `nested_query` use enter/leave at a dynamic depth. Reentry into a recursive mutex retains one copy of the invariant. `handler_step` projects a successful call and `protocol_step` tracks control for a live issuer. |
| [Protected allocation](../../../Silmaril/Machine/SQLiteCSL/Buffer/README.md) | `resize_and_free` handles two clients using one mutex. The unit of ownership is the whole arena. An unsuccessful positive resize retains the saved pointer. Successful resize retires the old generation. The calls are atomic and the client uses the allocation model. |

The [additional checks](checks.md#additional-results) include the
dialect and fixture theorems. The machine and ELF guides give their
own replay procedures. Later work covers
[C body types](https://github.com/hiloopai/silmaril-lean/pull/12314),
[mixed handlers](https://github.com/hiloopai/silmaril-lean/pull/12335) and
[try-lock and interfering bulk loops](https://github.com/hiloopai/silmaril-lean/pull/12340).
These client comparisons still require linking evidence for claims
about the actual shared library.

- [ ] Pin build, ABI, symbol and version, dependencies, supported
  entry points, failure codes, widths and ownership of buffers and
  handles. Distinguish the x86-64 SQLite 3.54.1 `-O2` image used
  for the mutex and VFS cuts from the `-Og` leaf image.
- [ ] Give each instruction typed argument and result profiles, purity
  and footprint. Instantiate the direct and label languages, native
  calling convention, substitution and interpretation. Prove a return
  relation and a frame theorem on the admitted inputs.
- [ ] Start from [two checked leaves](../../../Silmaril/Elf/Corpus/SqliteDaslBag/Seam/Thms.lean).
  `ogLeafPair_dasl_exeLoaded_sound` concerns `sqlite3_threadsafe` and
  `sqlite3Get4byte`. Separate constants and reads. Account for the
  exact loaded bytes, layout, ABI, endianness and permitted caller
  clobbers. List opaque entries, gaps and external callbacks separately.
- [ ] Compose [mutex dispatch](../../projects/databases/sqlite-mutex.md),
  [pthread unlock](../../projects/databases/sqlite-pthread-unlock.md) and
  [release semantics](../../../Silmaril/X86/Concurrency/Sqlite/Release/Thms.lean).
  Track owner, recursive depth, null, callback selection and wakeup.
  The decoded locked exchange spans four bytes. The one-byte release
  model alone cannot justify the access footprint.
- [ ] Test the [VFS read](../../projects/databases/sqlite-vfs-read.md) with a
  handler contract, short reads and an error. Check allocation/free
  and lock ownership across threads. Record which clients and linked
  entry points satisfy the dialect laws under each memory model.
