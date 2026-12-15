# Connecting the calculi to Silmaril

The following inventory includes public headers through
`bf923c337229665d3a1d4ae925c0933af5584dad`. Its links identify
the statements and conditions for further comparisons. Each
describes its **own** language and observations. The [source audit](README.md)
separates ports of Neel Krishnaswami's proofs from new Silmaril work.
In particular, an agreement theorem between two existing Silmaril
presentations does not establish agreement with λ_lab.

## Let family

The new [intrinsic syntax bridge](../../../../Silmaril/Calculi/SSABridge/Thms.lean)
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
- [Equation transport](../../../../Silmaril/Calculi/SSABridge/Equations/Thms.lean)
  gives `toIter_eqv` into `AbortEquiv`, and `sequenceAborts_eqv`
  into the historical theory after sequencing aborts. The
  [relational comparison](../../../../Silmaril/Calculi/SSABridge/Relational/Thms.lean)
  `Relational.interp_eq_iff` reflects finite returns in the relation
  model. It cannot distinguish two computations with no returns.
- [Label lowering](../../../../Silmaril/Calculi/SSABridge/Labels/Thms.lean)
  gives `labelCode_subst`, `labelCode_ssubst`, `labelCode_eqv` and
  `recordRegion_eval_iff`. The stoup substitution result is an
  equation. Repacking a record’s left-nested tags as right-nested
  tags preserves the exit number. In the
  [label model](../../../../Silmaril/Calculi/SSABridge/LabelModel/Thms.lean)
  `Relational.record_interp_eq_iff` reflects equality of source
  denotations from the numbered returns at all typed inputs.
- [Parallel tree interpretation](../../../../Silmaril/Calculi/SSABridge/Trees/Thms.lean)
  gives `Parallel.lower_den` for a successful lowering of an
  `SSA.Ref.RTm`. The comparison includes the scheduler and both
  result binders. Ghost instructions are outside this compiler’s
  signature. Compare the fork/join calculus separately.

| Interface | Existing evidence | Comparison to establish |
| --- | --- | --- |
| [Categories](../../../../Silmaril/Semantics/Categories/Thms.lean), [Elgot](../../../../Silmaril/Semantics/Elgot/Thms.lean), [monad instances](../../../../Silmaril/Semantics/ElgotMonads/Thms.lean) | Premonoidal, distributive and strong Elgot Freyd interfaces. `LawfulElgotMonad` supplies iteration laws. | Identify choices of objects, products, coproducts, strength, centrality and parameterized iteration with the indexed model. |
| [ITree](../../../../Silmaril/Semantics/ITreeInterpret/Thms.lean), [LetIter free trees](../../../../Silmaril/SSA/Isotope/LetIter/PaperExpression/Source/FreeTree/Response/Thms.lean) | `Interpret.initial` under smallness, `source_sound` for written expressions. | Map actions and replies, bottom, silent steps and fresh names. Compare weak tree equality to agreement of runs. |
| [LetSeq and LetCase](../../logic/lambda-iter-family.md), [LetCase Freyd laws](../../../../Silmaril/SSA/Isotope/LetCase/Categorical/Equations/Thms.lean) | `seqCaseCoHom`, `caseIterCoHom`, `denote_equiv`, `denote_abortEquiv`. Direct case semantics needs coherence, shared tensor comparisons, central unit and pure primitives. | Restrict λ_iter to each grammar. Compare typed derivations, evaluation order and the precise equations, including initiality and abort sequencing. |
| [LetIter](../../../../Silmaril/SSA/Isotope/LetIter/Thms.lean), [thesis bridge](../../../../Silmaril/SSA/Isotope/Bridge/Thms.lean), [thesis models](../../../../Silmaril/SSA/Thesis/Categorical/Thms.lean) | `categorical_denote_eq`, `equiv_iff`, `semantic_iff_semantic`, `uniqueHomCategorical`. The last result is initiality into algebras with the required coherence and model laws. | Map the two source effects to a specified primitive purity test and endpoint bound. Prove an interpretation square and a statement about reflection for the chosen relation. |
| [LetPar](../../../../Silmaril/SSA/Isotope/LetPar/Thms.lean), [LetParCase](../../../../Silmaril/SSA/Isotope/LetParCase/Thms.lean), [LetParIter](../../../../Silmaril/SSA/Isotope/LetParIter/Thms.lean) | `embed_seqCase`, `embed_caseIter`, `denote_embed`, `sound` under lawful Elgot iteration and parallel pairing. [Ordered refinement](../../../../Silmaril/SSA/Isotope/LetParIter/Refinement/Thms.lean) gives `staged_le_independent` with monotone composition. | Relate independent result pairing to the two-thread and fork/join presentations. Specify storage and lifetime of results, separation of resources and which schedules are visible. |
| [Brookes SC](../../../../Silmaril/SSA/Isotope/BrookesLetParIter/Thms.lean), [canonical lowering](../../logic/brookes-letpariter-generated-soundness.md) | `completed_sound` compares finite completed words and results. General `GeneratedSoundness.sound` takes rule proofs for its comparison relation. | Compare productive prefixes, silent divergence and blocking separately. Check the [purity guards](../../logic/brookes-letpariter-obstruction.md) before using any counterexample. |
| [LambdaSSA](../../../../Silmaril/SSA/Isotope/LambdaSSA/Complete/Thms.lean), [Kleisli interpretation](../../../../Silmaril/SSA/Isotope/LambdaSSA/Kleisli/Thms.lean) | `Complete.eqv_iff_valid` for the strengthened exact region theory, `categoricalRegionDenote_eq` under coherence. `iterSSAIso` uses an observational quotient and a single exit. | Extend the label lowering to lexical blocks, and compare preservation and reflection for the **named equational** relation. Compare ordinary blocks and their dominance derivations separately. |
| [Equational institutions](../ssa-equations.md) | New Silmaril work. `Semantics.comorphism`, `unique_extension`, `entails_iff` with a retraction, and Kleisli diagram models. | `Freyd.iter_linked_iff`, `lab_linked_iff`, `entails_C`, `entails_D` and `Lowering.entails_iff` cover the intrinsic and inherited equations. Verify each theory morphism on actual instructions and equations. |

[Ordered finite products and coproducts](../ssa-indexed-products.md)
give a shared, order-sensitive encoding of field families, including the
empty and singleton cases. Use the conversion proofs when comparing
records to differently bracketed exit tags. See the
[intrinsic indexed extensions](../ssa-indexed-krishnaswami.md) for
the purity restrictions on reconstruction and the
[pure MLIR comparison](../mlir-ssa.md) for multi-result operations.

The choice of equations matters. [Categorical reflection](../ssa-categorical-reflection.md)
documents `directAbort_valid_and_not_equiv` for historical LetIter and
`flatRequest_valid_and_arrow_ne_moved` for standard LambdaSSA. The
[LetIter categorical quotient](../../../../Silmaril/SSA/Isotope/LetIter/Categorical/Equations/Thms.lean)
offers `ofTerm_eq_iff_valid` in the empty free context. For a named context
check slot visibility or use the [ambient quotient](../../../../Silmaril/SSA/Isotope/LetIter/Categorical/Equations/Named/Ambient/Thms.lean).
The [writer countermodel](../../../../Silmaril/SSA/Isotope/LetIter/Counterexample/Thms.lean)
also limits soundness of let-η under weaker model assumptions. In LambdaSSA
the opt-in complete relation treats instructions as effectful and strictly
extends the standard relation. To settle *ssa* §5.3, first transport the
relations and witnesses to the **same** signatures, terms and model class.

- [ ] Check the entire path from each sequential fragment through λ_iter,
  λ_lab and the chosen LambdaSSA relation, including inverse/composition
  laws on the admitted image and a separating example outside it.
- [ ] Check each parallel fragment's embedding and the fork-based
  interpretation on well-typed interfering programs, for the observation
  it actually preserves. Compare refinement and equality separately.

## Separation logic

- [ ] Relate [assertion transport](../../../../Silmaril/Logic/Separation/Thms.lean)
  (`Assertion.denote_map`) and the [parameterized logic](../../logic/logic-hoare-separation.md)
  to `Ref.Assn`, entailment, framing, ghost binders and syntax of
  formulas. Supply (W1) and (W2) for the intended resource.
- [ ] Reuse [typed heap requests](../../logic/letiter-heap-reindexing.md)
  and `denote_trace_equivariant`. Their handler can reuse a freed
  index and has no reply for an absent cell. Explain fresh-name
  restriction, non-invention, fault, blocking and the lifetime of
  references in the comparison.
- [ ] Map the concurrent rule premises to
  [process CSL](../../../../Silmaril/Process/Mt/Csl/Thms.lean)
  (`no_fault`, `no_race`, `adequacy`), including ownership,
  invariants, atomic primitives, dynamic splitting and obligations.
  [Process adequacy](../../../../Silmaril/Process/Mt/Csl/Proc/Thms.lean)
  includes a conditional `mt_adequacy_tso` with `Task.tsoSound`
  and `LocalAcc`. The [private-buffer fragment](../../../../Silmaril/Process/Mt/Drf/Own/Thms.lean)
  has `mt_adequacy_tso_own` under `Disc`. Keep its synchronized-fault
  observation and [dynamic ownership](../../../../Silmaril/Process/Mt/Drf/Own/Dyn/Thms.lean)
  conditions explicit.

The new [separation institution](../ssa-separation-institution.md)
already proves `Process.Triple.forkJoin`, `Process.Triple.sound`,
`Mutex.critical_triple`, `Counter.lost_update` and
`Counter.locked_exits`. This is partial correctness for interleaving
with a shared invariant. Fork/join is structured and waits for two exits.

- [ ] Identify the source resource and its frame algebra in this
  institution. Compare dynamic ids, stop tokens, detach, total
  obligations, and equality of pools with more than two threads.
  Instantiate a theory morphism with an actual implementation and
  prove that the reduct preserves specifications and the claimed
  equations. Safety by itself does not imply equality.

## Memory and races

The [source RA model](assertions.md#ra) is indexed by names and views.
The following comparisons are new Silmaril work. The differences in
their observations matter even for loop-free programs.

| Public interface | Existing guarantees and boundaries |
| --- | --- |
| [Sail blocks](../../../../Silmaril/Machine/MemInterface/V2/Sail/BlockBridge/README.md) | `schedule_iff`, `sc_iff`, `tso_iff` compare interleaved LambdaSSA evaluations to successful finite request words. Single bytes and MFENCE. `SB.tso_allowed` and `SB.sc_forbidden` separate TSO and SC. |
| [Completing SSA blocks](../../../../Silmaril/Machine/MemInterface/V2/Sail/BlockModels/README.md) | `base_iff`, `tso_to_ra`, `checked_to_conflict`, `checked_drf`. Return and final-heap projections restrict complete outcomes. Race detection can still consider incomplete prefixes. |
| [Source terms for Sail](../../../../Silmaril/Courses/ConcurrentSSA/Sail/README.md) | `threads` represents each typed block with λ_iter and the native LetIter evaluator. `store_buffering` uses a concrete source term. There is no source pool in this scheduler. |
| [Sail byte RA](../../../../Silmaril/Machine/MemInterface/V2/Sail/RA.md) | `RA.of_tso`, `RA.of_sc`, `RA.of_tso_prefix` keep the global word and both control endpoints. TSO starts empty. Final heaps agree after draining. `undrained_counterexample` demonstrates the need for this condition. Every ordinary store releases and every load acquires. |
| [Axiomatic x86](../../../../Silmaril/Machine/MemInterface/V2/Sail/AxiomaticBridge/README.md) | `blocks_iff` compares drained TSO to candidates on **per-thread** words. `lattice_candidate` uses [inclusions](../../../../Silmaril/X86/MemoryModel/Lattice/Thms.lean) into axiomatic RA and plain catch-fire. Within a thread, overlapping footprints must coincide for this comparison. Lattice RA ignores fence synchronization. |
| [Sail race UB](../../../../Silmaril/Machine/MemInterface/V2/Sail/RaceUB.md) | `detects_iff`, `sc_fault_iff`, `runs_iff_of_no_fault`. A reachable first racing request admits every observation from the given initial state. Choose read/write plus write/write or just write/write conflicts. Plain accesses do not synchronize. The optional protocol supplies spawn/join and mutex edges. |
| [Nominal RA](../../../../Silmaril/Machine/MemInterface/V2/Sail/NominalRA/README.md) | `of_ra`, `of_tso` and `of_sc` realize Sail words in Krishnaswami’s machine for reserved addresses and thread names. Forward simulation of finite successful one-byte loads and stores with a drained TSO endpoint. |
| [Sail race policies](../../../../Silmaril/Machine/MemInterface/V2/Sail/RaceLadder.md) | `ladder` compares write/write UB on each of SC, TSO and RA. Full conflict UB is common to the three bases. For the separate [whole-cell dialect](../../../../Silmaril/SSA/MemoryDialects/Thms.lean), see `ww_tso_le_ra`, `full_ra_iff`, `Owns.raceFree` and the separation triples. |
| [Brookes RA](../../../../Silmaril/Semantics/BrookesRA/Coverage.md) | Rational intervals, RMWs, fork/join views and closure of traces. Review the failed closure and unit laws before using this as a monad. |
| [Isotope undefined behavior](../ssa-ub.md) | Free addition of UB primitives and ordered axioms, literal-unit typed bridges, operational and selected-exit observations. Compiler refinement places the target below the source. |

- [ ] Relate source heaps, allocation, names, thread views, SC-current
  states and CAS to a typed byte layout. Prove preservation of reads,
  updates and released views beyond the one-byte simulation. Address
  overlap, fresh allocation and the converse direction explicitly. Test two readers, publication, fences and RMW.
- [ ] Extend the finite comparison beyond the block language to pools and their
  completion criteria. For standalone requests,
  [`RaceUB.of_ra`](../../../../Silmaril/Machine/MemInterface/V2/Sail/RaceUB/RA/Thms.lean)
  completes **SC ⊆ drained TSO ⊆ RA ⊆ conflict-UB**.
  `Protocol.ra_iff_sc_of_no_fault` gives DRF–SC for explicit
  synchronization. [`ra_not_subset_sc_ww`](../../../../Silmaril/Machine/MemInterface/V2/Sail/RaceUB/StoreBuffering/Thms.lean)
  refutes the last inclusion with writes-only UB over SC. Check the
  effect of mixed atomic and plain accesses, initially absent bytes,
  errors and composition with the [nonrecursive mutex](../../../../Silmaril/Machine/MemInterface/V2/Sail/Mutex/README.md)
  and [futex](../../../../Silmaril/Machine/MemInterface/V2/Sail/Futex/README.md)
  protocols. A fault in one
  candidate and a reachable program fault have different quantifiers.
- [ ] Transfer the CSL invariant to the issued requests and prove
  race freedom for the chosen conflict policy. Supply progress, liveness
  or [fairness](concurrent.md#fairness) hypotheses separately.
- [ ] Interpret UB and refinement at the level of terms and contexts.
  Check prefix composition after a race, unselected branches, loops
  without returns, and maps of signatures. Preserve the differences
  between fault, undefined behavior, blocking and divergence.

## SQLite shared library

A dialect of `libsqlite3.so` is an application of the calculi. Specify
the **ELF image** and the **typed instruction signature** independently.
An instruction interpreting a library call can be tested against an
abstract specification without having proved its linked implementation.
Use the [SQLite proof inventory](../../databases/sqlite-linux-e2e-audit.md)
and [function bags](../function-bags.md) for the existing boundary.

The new [call dialect](../../databases/sqlite-ssa-calls.md)
in `Silmaril.SSA.SQLite.CallsABI` has `iterSig`, `Site.app`,
`check_spec`, `lower_let_inline` and `frames_bind`. It admits fixed
signatures with up to six register arguments. A contract and a
successful lowering are required for the inlining result. A frame
on the final state does not exclude transient writes. For mixed
instruction streams compare the [Sail API extension](../../../../Silmaril/Machine/MemInterface/V2/Sail/Extension/README.md)
and its premises for hiding calls.

Other public interfaces use different input evidence.

| Interface | What still needs checking at composition |
| --- | --- |
| [Simple profiles](../../../../Silmaril/SSA/SimpleProfiles/Thms.lean) | Interpret typed effect trees, discharge memory and call preconditions and connect each body to the released ABI. |
| [MachineIR](../../../../Silmaril/Machine/MachineIR/Thms.lean) | `validate_sound` and `run_sound` concern checked instruction slices and interpreter runs. Show fetched bytes, legal decode boundaries, selected functional entry and exit behavior. |
| [Integer summaries](../../../../Silmaril/Machine/SQLiteInt/Thms.lean) and [SIMD summaries](../../../../Silmaril/Machine/SQLiteSIMD/Thms.lean) | `summarize_sound` requires success on the given operation. A static classification of sites alone cannot establish control flow, termination, concurrent observations or semantic correctness of an entire function. |

- [ ] Pin build, ABI, symbol and version, dependencies, supported
  entry points, failure codes, widths and ownership of buffers and
  handles. Distinguish the x86-64 SQLite 3.54.1 `-O2` image used
  for the mutex and VFS cuts from the `-Og` leaf image.
- [ ] Give each instruction typed argument and result profiles, purity
  and footprint. Instantiate the direct and label languages, native
  calling convention, substitution and interpretation. Prove a return
  relation and a frame theorem on the admitted inputs.
- [ ] Start from [two checked leaves](../../../../Silmaril/Elf/Corpus/SqliteDaslBag/Seam/Thms.lean).
  `ogLeafPair_dasl_exeLoaded_sound` concerns `sqlite3_threadsafe` and
  `sqlite3Get4byte`. Separate constants and reads. Account for the
  exact loaded bytes, layout, ABI, endianness and permitted caller
  clobbers. List opaque entries, gaps and external callbacks separately.
- [ ] Compose [mutex dispatch](../../databases/sqlite-mutex.md),
  [pthread unlock](../../databases/sqlite-pthread-unlock.md) and
  [release semantics](../../../../Silmaril/X86/Concurrency/Sqlite/Release/Thms.lean).
  Track owner, recursive depth, null, callback selection and wakeup.
  The decoded locked exchange spans four bytes. The one-byte release
  model alone cannot justify the access footprint.
- [ ] Test the [VFS read](../../databases/sqlite-vfs-read.md) with a
  handler contract, short reads and an error. Check allocation/free
  and lock ownership across threads. Record which clients and linked
  entry points satisfy the dialect laws under each memory model.
