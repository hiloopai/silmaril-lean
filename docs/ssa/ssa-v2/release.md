# What the SSA release covers

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md) wrote
*ssa-v2*. The reference revision is
`80df7eaef18731316a51ccf036a32b6eb662b033`.
For λSSA see [Jad Ghalayini and Neel Krishnaswami](papers.md).
The [current decisions](current.md) cover public main through
[`6da08fa53a`](https://github.com/hiloopai/silmaril-lean/commit/6da08fa53a527a4d2b9923b696c8b3192136ebdc)
on 16 December 2026, plus the [record corollaries](#from-weakening-to-record-equations)
and [T5 singleton theorem](comparisons/revisions-dec16.md#one-outcome-for-a-deterministic-unit).
For the 42-note revision see [safety and erasure at 97309f8](comparisons/revisions-dec16.md).
The 44-note revisions have separate comparisons of
[CAS and program equality at bed92cca](comparisons/dec16-latest.md),
[atomic allocation and pool exits at 1e57f9a6](comparisons/protocols-1e57f9a6.md)
and [the CAS lock and plain counter at 23870e57](comparisons/cas-use-23870e57.md).
Their primitive concurrent record rules leave the base claims below unchanged.
For the 45-note revision see [message passing and run validity at
a2ebf544](comparisons/refinement-a2ebf544.md). The new G and H labels
there are local to the concurrent proposals.
[Decision 67 at e62cbca4](comparisons/refinement-e62cbca4.md)
adopts validity on runs for partial triples. See that comparison
for the scope of subsumption and the separate deadlock tests.
[Resource ownership at 5f29657e](comparisons/resource-bounds-5f29657e.md)
checks the finite capacity of CAS units and explains why the proposed
race example already fails SC run validity.
[Pool rules at 865fa836](comparisons/pool-rules-865fa836.md) cover
J0–J3, the conditions on observation and the revised SC-to-RA claim.
After [J5 and synchronization](krishnaswami-pool-laws.md),
[Krishnaswami’s B3 and B4a release](krishnaswami-syntax.md) is pinned to
`146c6de8f986ac823e6d6bff7aee3a5f86d5a283`. B3 lets an interpretation
index terms and judgments before a machine is chosen. B4a identifies
the exchange clause for a lifted specification with the ordinary action
clause, using empty transfers. The
[comparison at 2920f0f3](comparisons/interpreted-actions-2920f0f3.md)
covers the later observation guard, O1 and the run proofs.
[Krishnaswami’s guarded rules at `899e2461`](krishnaswami-guarded.md)
add the policy introduced at `2920f0f3` to both observation typing and
congruence. At each inhabited framed input, check functionality and
`Interpretation.Observable`. The default `True` discharges only the policy.
See also the [six synchronization clauses, J0–J6 and O1](comparisons/synchronization-899e2461.md).
[Comparing valid runs at d5ca7124](comparisons/run-order-d5ca7124.md)
maps the new five-observation order to the library’s structural and
thread laws. With fixed posts, one upper triple suffices.
[Run validity and signature designations](comparisons/designations-311db28d.md)
distinguishes J9, K1–K3 and R0–R2 at `1df3cb17` from the change of
parameters in B3′. Through `311db28d`, B4b is still a proposal for
operations with resource transfers.

At [`1df3cb17`](krishnaswami-run-safety.md), import
`Silmaril.SSA.KrishnaswamiRunSafety.Thms` for K3 and R0–R2.
The [comparison through `da1f1f58`](comparisons/run-order-da1f1f58.md#what-the-later-source-proves)
separates Krishnaswami’s later proofs from the APIs at this pin.
For B3′ use [`KrishnaswamiDesignations`](krishnaswami-designations.md)
at `311db28d`. Its conversions preserve the particular designation,
machine and observation policy of each earlier model.
At [`38a3f6c3`](krishnaswami-erasure.md), `KrishnaswamiErasure`
adds R3–R4, R6, the order-based read-only and subsumption proofs,
and RA safety through a memory erasure. The parameterized RA relation
can be used without an SC action machine.

Use [`KrishnaswamiOpSpecs`](krishnaswami-op-specs.md) at `db2bf41d`
for annotated exchanges, lifted ordinary specifications and
`EqSem.poolR`. In the eight commits through
[`e12336bd2bf1086fc0c25a4b0fdf748215ba19a5`](krishnaswami-stage-ops.md), Krishnaswami adds the
machine-independent typing proof (B5a, excluding read-only invariance
and both effect transfers), the atomic exchange clause and the
[decision 69 premise](comparisons/partial-locksets.md).
His R7 proofs now include the [join and detach laws](comparisons/handle-order.md)
and [fork–fork and fork–join](comparisons/thread-order.md).
Those two links give Silmaril’s independent proofs on the fault-free
domain. Use the earlier `db2bf41d` API for the client below.

**Later source through `e1f18b62aefa62af75276aac76d6e8d9d032bd37`.**
Krishnaswami proves the remaining two fork laws on runs under I0 and
derives the SC read-only premise from segment effects and locality.
He also proves validity in the atomic stage relation for all nine
operations. At either mode, exclude `roInv`, `eqEffectReg` and
`eqEffectLab` at flag `false`. This gives partial safety. See the
[CAS transfers](comparisons/cas-stage.md) and the
[obstruction to a one-point effect algebra](comparisons/action-grade-bound.md#can-a-safety-example-use-a-single-grade).

These independent results use the released SC and RA interfaces.

| Question | Result and limit |
| --- | --- |
| [Does X1 keep an arbitrary rule set?](comparisons/action-grade-bound.md) | No, even with identical signatures and contracts. If only action grades change, a bound and region effect weakening suffice. Equal action grades need no extra rule. General strict transport of annotated terms is separate. |
| [Does SC fault freedom give run validity?](comparisons/run-domain.md) | Yes for region denotations under W1 with universal return post and empty principal stop post. The scheduler counterexample needs a child that returns into the outbox. No region denotes that tree. |
| [Does a typed SC context preserve blocking as well as exits and divergence?](comparisons/scheduled-contexts.md) | Yes from run equality or a derived standard inner equation. With I0, a one-way comparison of complete regions gives outcome inclusion. The [outer determinacy theorem](comparisons/outer-equations.md) discharges `det`. [Outer uniformity](comparisons/outer-uniformity.md) fails in general even with I0. The standard heap case remains open. |
| [Can I use a fault-free comparison in `Pool.LeR`?](comparisons/run-order-da1f1f58.md) | With a fixed stop post, validity of the upper tree suffices. For `LeRet` under W1 and formula equivariance it suffices to exclude returns from its children. R5 framing and forgetting apply directly to the released order. |
| [Does the K3 read-only rule hold on runs?](run-invariance.md) | Yes with W1 and the segment premise, even for assertions that inspect the lockset. [Direct typing](run-typing.md) includes both inner effect rules. For standard segment effects, check the machine and specification laws, `ActValid` and equality at the type for SC-valid input axioms. |
| [Does preserving the pool part suffice for the same conclusion?](comparisons/partial-locksets.md) | No. Two valid exit assertions can require different locksets. Decision 69 requires the added assertion to ignore the lockset in partial mode. For uniform strengthening, it suffices to check every reset at each reachable result. |
| [Can a run-valid base tree jointly deadlock?](comparisons/base-progress.md) | No under I0 (no defined action has an empty outcome set). This proves concurrent refinement §4.8 even for divergent trees. The premise excludes thread nodes such as lock acquisition. |
| [When does SC refinement reverse?](comparisons/deterministic-pools.md) | §4.5(ii) holds below a run-total deterministic base tree, even with fresh allocation. The divergent [two-cell choice](comparisons/divergent-choice.md) is strictly below freeing both. Contrary to the hand claim, the choice itself witnesses deterministic pool equality under `Ψ_det`. |
| [Can two replacements ignore a third thread?](comparisons/intermediate-fault.md) | No. The §4.11 example proves both selected comparisons and exhibits a local fault in the intermediate pool. The final observation inclusion still holds. |
| [Which SC axioms preserve joint deadlock?](comparisons/thread-axioms.md) | Fourteen retain their premises on the two-sided fault-free domain, including [all eight handle laws](comparisons/handle-order.md). In acquisition exchange, equal names or a full unheld share of either lock suffice. Two distinct half shares refute both directions, even in typed syntax. The [guarded derivations](comparisons/guarded-equations.md) preserve all five observations. |
| [Do mixed RA runs coincide with strong SC?](comparisons/mixed-sc-bounds.md) | Both SC ⊆ RA and RA ⊆ SC♭ can be strict. Exclude RA faults for the lower bound. Use consecutive histories for the upper bound. With both premises, if every readable CAS mismatch has the latest value, strong SC is exact for erased outcomes and possible deadlock. |
| [Can a guarded typing establish atomic RA safety?](comparisons/mixed-derivations.md) | Yes, also for [independently designated signatures](comparisons/mixed-designations.md), given compatible instructions and observations. With `roInv`, universal typed safety requires `ReadOrbit`. Either typing mode gives partial safety. A fitting initial world gives fault freedom and the post on every exit up to renaming. |

[Historical checks](checks.md) identify the exact revisions used for
the larger replays.

**The pinned Lean port is complete. The mathematical claims have a
mixed verdict.** All 495 topics have public headers. Some statements
in the notes are false as written. Others require extra typing,
ownership or progress premises.

**Remaining derivability check.** Can one take a meet or hide an
existential witness in a [label equation](#base-19-record-equations)
under the original premises? Both conclusions hold semantically.

- For each of the [28 notes](#claims-in-the-28-notes), follow its group
  heading to one of the six detailed comparisons.
- For a library client, start with the [public interfaces](#public-interfaces)
  and the [import check](current.md#check-the-public-imports).
- For remaining work, see the [outstanding statements](#outstanding-statement-checks)
  and the [narrower questions and proposed extensions](#questions-distinct-from-these-obligations).

## Public interfaces

These are the release criteria for a library client. The
[independent import test](current.md#check-the-public-imports) resolves
the names in [current-api.tsv](current-api.tsv) and compiles worked
examples. The first column there selects a family or comparison.
For a model, distinguish an interface that **takes** law proofs from
a construction that **supplies** them.

| Goal | What a client can use | Limit of the claim |
| --- | --- | --- |
| Port the original proofs, with their provenance | [Header inventory and replay](checks.md#silmaril-results), including the four topics absent from the source root. [Corrections](corrections.md) preserve differences from the pin. | Later judgments have their own imports. The coverage of the Lean tree says nothing by itself about prose. |
| Generate well-typed terms | [Named forms](../guides/ssa-label-syntax.md) for λ_iter, λ_lab and EEC†, [lexical, block and graph syntax](../guides/ssa-region-syntax.md), [recursive generator](clients.md#generate-a-typed-program) and [concurrent programs](../guides/ssa-csl-audit.md). | `Tm`, `LTm`, `Val`, `Cmp` and `Rgn` track the context and shape. `WfProg` includes a dominance witness. `Ref.RTm` and `CTm` still need a `Der` or `CDer` for a refinement, effect and mode. The graph elaborator may use choice. There is no promised decision procedure for arbitrary entailments. |
| Interpret sequential programs | [Syntactic, indexed and ordinary Freyd, strong Elgot, direct and dual EEC†, relational and powerset models](sequential.md#models), [graded](../guides/ssa-graded-iteration.md) and [higher-order](../guides/ssa-higher-eec.md) extensions. | In EEC† the direct and label effects may differ. On Set a strong Elgot monad supplies a common model. For general bases use the [realization criterion](sequential.md#models). The full interpretation needs the uniformity side conditions. |
| Interpret state, assertions and threads | [Total and partial local heaps, global state, heap algebras](../guides/ssa-heap-local.md), [predicate transformers, dominance and powerset](comparisons/transformers.md), [trees, segments and resumptions](../guides/ssa-resumption-model.md), [pools](../guides/ssa-pool-bisim.md), [standard heap and RA](comparisons/ra.md). | The local strength uses separating tensor. A partial heap bottom collapses several failures. The scheduler can distinguish faults, blocking, exits and divergence. Some constructions are semantic and noncomputable. |
| Compare signatures, theories and models | [Institution atlas](../guides/ssa-institution-atlas.md), [generic equation diagrams](../guides/ssa-equations.md), [Kleisli image](../guides/ssa-kleisli-image.md), [concrete contract adapters](../guides/ssa-institution-adapters.md). | Satisfaction transports a sentence to a target model and tests the source in its reduct. Reflection of consequence needs enough expansions or a direct argument. Even [zero-premise Set validity differs](../guides/ssa-unconditional-consequence.md). |
| Validate a sequential implementation | [Derivation transport and model pullback](comparisons/data-implementation.md) allow different data and logical sorts. [Run a client](current.md#validate-a-sequential-rewrite-across-signatures) for regions and labels. | Proof transport needs exact axiom images. A target proof gives a semantic source equation on framed inputs where both source terms are safe in the reduct. |
| Prove CSL using either interface | [One join theorem in both APIs](clients.md#prove-a-join-contract), [direct and institutional contracts](../guides/ssa-csl-audit.md), [generic shared-state CSL](../guides/ssa-separation-institution.md). | `valid_iff` identifies validity of judgments. Use `sem_iff` for the relational reading of equations. Native total safety tracks levels and obligations. Process completion uses a separate must-terminate predicate. |
| Compare the Let family and λSSA | [LetSeq, LetCase, LetIter and the three parallel forms](integration.md#let-family), [historical equations](../guides/ssa-native-equations.md), [dataflow normal forms](../../../Silmaril/Calculi/SSABridge/Dataflow/README.md). [Positional LetIter](acceptance.md) reflects λ_iter and inherited λ_lab equations in the abort extension, also on open inputs. | Choose an equation theory, an execution test or a compiler image. The historical theories distinguish some categorically equal terms. Reflection for parallel dataflow uses pure fork operands. |
| Use finite arities, blocks, feedback and MLIR | [Ordered products and sums](../guides/ssa-indexed-krishnaswami.md), [parallel lowering](../guides/ssa-indexed-parallel-lower.md), [nested λSSA](../guides/indexed-lambda-ssa-nested.md), [flat padding](../guides/indexed-lambda-ssa-flat-faults.md), [ordered loops](../guides/mlir-ssa-ordered-traces.md) and [recursive captures](../guides/mlir-ssa-recursive-captures.md). | Use a candidate equivalence to test an independently supplied target. Canonical spelling, the legal padding domain, effects before divergence and the permitted capture grammar matter. |
| Model memory, synchronization, allocation and bulk calls | [Sail selector](clients.md#choose-a-sail-model), [guarded calloc and futex client](clients.md#initialize-a-futex-word), [transferable byte permissions](../../../Silmaril/Machine/MemInterface/V2/Sail/RangeOwnership/README.md). | SC, drained TSO and RA, both race policies, generic and recursive mutexes, atomic words, futex wait/wake/resume, allocator lifetimes and copy/move/fill have public APIs. [Mixed protocols](../../../Silmaril/Machine/MemInterface/V2/Sail/FutexDRF/README.md) require their own invariants. |
| Give the SQLite library a typed instruction dialect and relate representations | [Dialect and checks by level](#sqlite-dialect). | Symbolic instruction coverage, translation of a typed function and verification of a deployed binary are distinct claims. |

**Availability.** No missing public import was found for these families.
This is a representative test of intended usage. It neither checks
every constructor in every extension nor turns a specification
parameter into a verified concrete implementation.

**End-to-end tests.** [Two runnable clients](acceptance.md) show how
to use a native equation to validate recursive MLIR observations or
transport a total threaded heap contract. The
[Sail lifetime client](../../../Silmaril/Machine/MemInterface/V2/Sail/LifetimeOwnership/README.md#public-client)
uses the original scheduler across allocation, fork, join and free.

### SQLite dialect

- [Call signatures](../../projects/databases/sqlite-ssa-calls.md) check permitted
  sites, argument/result profiles and lowering to the register ABI.
  [Pointee views](../../projects/databases/sqlite-ssa-call-views.md) use
  `CallsABI.Nominal.Views.Syntax` for `Dialect.voidTerm`. The
  projection can lose distinctions. A signature alone supplies no
  behavior for a foreign call.
- [Simple profiles](../../projects/databases/sqlite-ssa-simple-profiles.md),
  [C](../../projects/databases/sqlite-c-lifting.md),
  [LLVM](../../projects/databases/sqlite-llvm-lifting.md) and
  [MLIR](../../projects/databases/sqlite-mlir.md) compare the indicated bodies
  in typed and erased views. Both LLVM views and the MLIR permission
  tests cover all 19 fixtures. The shared scalar compiler covers 18.
  Keep defined execution, object lifetime and aliasing premises.
- [MachineIR](../../../tools/sqlite-machine-ir/README.md) translates
  exact instruction bytes. `Dispatch.step_eq` and `program_iff`
  preserve the instruction result including refusal or fault.
  `SSA.program_typed` and `Iter.program_readback` address the
  machine program representations. On the [GCC SQLite 3.54.1 image](integration.md#what-the-counts-measure)
  the inventory has **215,082 sites** and **1,617 distinct nonempty
  function extents**. All sites have a symbolic summary. Reproduce
  with the receipt and `python3 tools/sqlite-machine-ir/inventory.py`
  followed by an output directory.
- [Four entry comparisons](../../../Silmaril/Machine/MachineIR/Typed/Thms.lean)
  cover three returns and a transfer to a foreign lock call, with
  explicit code, memory and ABI premises. Whole-library linking,
  callbacks and verification of all paths through a deployed binary
  lie outside the instruction-dialect criterion.

## Claims in the 28 notes

Use the six groups below to find the detailed comparison. The note
keys are the filenames without `.md` in [the line index](sections.tsv).
The [corrections at the pin](corrections.md#at-the-pin) also record
changes Krishnaswami had already made. Repeated assertions in a
calculus, theorem list and proof count as the same claim only when
their hypotheses agree. The [outstanding checks](#outstanding-statement-checks)
concern conclusions still lacking a proof or refutation at the written premises.

### [Sequential calculi and SSA](coverage/sequential.md)

`lambda-iter-and-eec`, `proofs`, `ssa`

- [Theorems A and B](coverage/sequential.md#how-much-iteration-do-the-translations-need)
  need only feedback commuting with a change of parameter. Soundness of
  the loop equations needs more. See the [Freyd presentations](../guides/ssa-freyd-action.md),
  [model hypotheses](comparisons/foundations.md), [duality and CPS](comparisons/translations.md)
  and the [signature-dependent answer for the §9.5 term model](sequential-acceptance.md).
- **Correction to SSA §2.8.** Unit and abort defeat the claimed literal
  round trip for atomic lets. `Kept` suffices. The equational round trip,
  [expression](../guides/ssa-expression-reflection.md) and [region](../guides/ssa-lexical-reflection.md)
  reflection hold on their stated fragments. [Where laws](comparisons/lexical.md)
  and [ordinary SSA](comparisons/ordinary.md) distinguish avoidance,
  reachability, dominance and pruning.

### [Heap and assertion models](coverage/models.md)

`heap-monad`, `lab-assertions-ideas`, `lab-assertions-powerset`,
`lab-sigma`, `lab-assertions-issues`, `lab-assertions-monad`

- [Local heap laws](comparisons/resources.md) include partial iteration,
  [accessibility](../guides/ssa-heap-accessible.md) and the [discard test](current.md#discard-in-the-local-heap-monad).
  The pointwise PER tensor fails. Two agreeing half shares give the
  advertised fractional inhale obstruction to W2 even with W1.
- [Historical powerset](coverage/models.md#lab-assertions-ideas-and-lab-assertions-powerset)
  covers the nine cell laws and the integer-loop lower bound with even
  one observable return. With the full predicate oracle, [S2–S4](../guides/ssa-powerset-structural.md)
  transport **one finite proof**, S5 eliminates framing with stable
  leaves and S8 lifts typed simple equations. [C1 reflection fails](../guides/ssa-powerset-c1.md).
  For [C3](comparisons/powerset-flowcharts.md), a guard varying with
  a ghost interpretation can defeat control completeness. Fixed
  predicates and freely varying actions give pointwise completeness.
- **S6 with only E1–E5.** Finite typing inversion still holds.
  In the [disjunction of action instances](coverage/models.md#lab-assertions-ideas-and-lab-assertions-powerset)
  each disjunct binds its own witnesses. A mandatory shared prefix
  fails with possibly empty sorts. Semantically equivalent inputs
  can admit different finite typings without extra entailments.
- **Thread monad §§2–3.** The four conditions on segments permit
  finite waiting without infinite coverage. Left unit fails.
  [Bounded nominal finality and the corrected coproduct](../guides/ssa-nominal-resumptions.md)
  have different hypotheses. Neither construction identifies the
  [later thread quotient](../guides/ssa-resumption-model.md) with the
  early frame families.

### [Base calculus, theory and proofs](coverage/base.md)

`lab-assertions`, `lab-assertions-theory`, `lab-assertions-proof`,
`lab-assertions-lean`

- **Corrections to §§1.1, 1.3, 3.8.** An equivariant map from locations
  to numbers can be constant. Cofinite spatial quantification need not
  be pure. The inhale wand can be too strong. Exhale and observation
  must test framed splits unless removal is determinate or observation
  functional. Inhaling a single cell can return a name in the stored
  value. The separate fresh binder in the allocation equation matters.
- [Replacement and M12](coverage/base.md#two-semantic-correspondences)
  cover arbitrary finite fresh vectors semantically and give a unique
  local heap computation at a fixed input under exact framing and a
  singleton successful outcome. The syntactic replacement rule in
  `Der` binds one name. [Countdown](coverage/base.md#loops-and-erasure)
  needs a well-founded order beyond natural ranks. Dropping progress
  can lose divergence.
- For derivability see [S2, S4 and S13](#base-weakening-insertion-and-sequencing),
  [S7](#s7-and-eliminating-a-typing-premise), [§1.9](#base-19-record-equations),
  [M0–M11](comparisons/actions.md) and [C0–C4](assertions.md#morphisms).
- [H1–H4](comparisons/data-implementation.md) allow changes of
  non-heap data and logical sorts. [Exact proof transport and safe
  model comparison](#sequential-implementation-maps) use different
  premises. A private reset can fail in a client.

### [Parallel composition, locks and dynamic threads](coverage/parallel.md)

`lab-assertions-par`, `lab-assertions-threads`, `lab-assertions-fork`

- [A1–A5](comparisons/parallel.md) include name conditions even for
  two-way A3 and [three ownership counterexamples](#ownership-tests-in-the-standard-heap).
  In §8.7 unrestricted acquisition can break sequencing of agreement.
  See [the two lock schedulers](#lock-claims-in-the-two-schedulers),
  [RA history counterexamples](comparisons/ra.md) and
  [maximality for separating tests](comparisons/ra-order.md).
- **Corrections to Parallel §10.** Keeping a scheduler choice reply
  loses determinism and read-only behavior. Rebracketing preserves
  restricted exits, faults and divergence under the support and machine
  hypotheses. Literal tree equality fails. This does not settle
  equations with escaping children.
- **Threads §§9–10.** Enabling the total clauses of greatest safety
  excludes finite blocking even in frames. A loop can still diverge.
  Closed disjunction and existential rules use an invisible, safe
  selector. Functional ghost observation implements it with owned
  witnesses whose distinct replies remain disjoint after framing.
  Open comparisons already split by part. Scheduler
  [fairness](../guides/ssa-fair-pools.md), propagation and eventual legal
  transfer have separate premises.
- **Threads §10.5 (1274–1285) proved.** For a valid exhaling filling,
  [`ctxEq_exhale_bot`](../../../Silmaril/SSA/ParallelAudit/Release/Thms.lean)
  equates exhale followed by divergence with immediate divergence
  in every pinned safe, non-stopping program with holes, under the
  region adequacy hypotheses. A context can bypass the hole and
  return. An open observer can detect the release at the very same
  standard contract. General closed loop simulation remains open.

### [Threaded syntax and laws](coverage/laws.md)

`concurrent/syntax`, `concurrent/proofs-syntax`,
`concurrent/equations`, `concurrent/proofs-laws`

- Compare [S7 by direction](../guides/ssa-thread-s7.md), [S11/T4](#s11-and-t4),
  [L1 validity](#l1-and-the-two-havoc-rules), [L2 thread laws](concurrent.md#thread-laws),
  [L3–L4](comparisons/contexts.md) and [T1, T1′, T2–T5](concurrent.md#adequacy).
  [Total standard S8](../guides/ssa-heap-total.md) works at both flags.
  [Partial inner S8](../guides/ssa-heap-exchanges.md) fails even with all eleven exchanges.
- **Corrections to syntax §§1, 3.** Label meet is a greatest lower
  bound precisely at equal component grades. A handle is exclusive
  but a totally typed program can return it unused. A competing
  thread can take an exhaled cell before refill. Read-only and
  deterministic programs may contain unreachable thread nodes.
- **Equations §§4.1, 4.6–9.** Removing determinacy or functionality
  can break congruence on the unrestricted machine. The concurrent
  ghost machine rejects the ambiguous cases. The [variant derivation
  and vector cancellation](coverage/laws.md#equations-4-and-proofs-of-laws)
  establish, respectively, a syntactic rule and semantic validity.
  Adding a single constructor for every vector length or showing
  admissibility over the smaller pinned table is a separate choice.
- **Feedback §§4.6, 4.14.** [#12720](coverage/laws.md#414-finite-exits-under-simulation)
  proves equality of completed open-pool exits from the full one-round
  pool equation and partial safety under W1 and the machine laws.
  In the standard heap use `FiniteFeedback.standard` with either
  equation flag and a total mediator before the second loop. No
  decreasing variant is needed. Finite coverage can differ.
  Divergence and infinite interaction require separate checks.

### [Machines, safety, segments and pools](coverage/concurrency.md)

`concurrent/README`, `concurrent/theorems`, `concurrent/lean`,
`concurrent/model`, `concurrent/proofs-machine`, `concurrent/proofs-safety`,
`concurrent/proofs-monad`, `concurrent/proofs-pools`

- The [family index](../guides/ssa-csl-audit.md#coverage-at-the-reference-revision)
  links the numbered statements. M1 has a [freeness theorem on Set](../guides/ssa-resumption-model.md).
  [K1–K8, G1–G6, P0–P9](comparisons/traces.md) use known names and
  precise transfers. [K2](../guides/ssa-pool-names.md) compares restricted
  replies. [P7](../guides/ssa-pool-bisim.md) covers unbounded thread depth.
  The original [P6 converse and exact context representation](comparisons/contexts.md)
  fail. [Typed adequacy](concurrent.md#adequacy) still holds.
- [Finite-path nonblocking](comparisons/nonblocking-paths.md) allows
  a different completing run. Some runs may block. [General local
  divergence transfer](../guides/ssa-local-divergence.md) fails.
  [Safe quotient iteration](../../../Silmaril/SSA/QuotientIteration/README.md)
  controls return names. Unrestricted many-to-one uniformity fails.
- **Correction to model §5.1, D9.** For non-stopping pool order,
  [`bind_order_iff`](coverage/concurrency.md#new-results) needs safety
  of the right composite in addition to ordered prefixes, a source
  post and ordered continuations on that post. A common post suffices
  under the support, monotonicity and machine assumptions. With
  only a source post, the right prefix can return an extra value
  whose continuation reads an absent cell. This refutes the safety
  requirement of the order. Raw observation inclusion is a separate test.
- **Machine and safety corrections.** Exclude observers that guess a
  name or reveal a private name literally. Either change can break
  associativity of observation bind. Hiding a witness can fail if
  the owned part’s support is forgotten. The safety test for a
  release can be vacuous on parts that fit no pool. On inhabited
  inputs the typing rules still require obligation tokens.
- **A5 and T4.** Even without ownership, havoc idempotence holds
  for agreement along named frames. With neither initial exhale
  enabled this says nothing about safety. The [literal fork–join
  test](#s11-and-t4) separates outer equality from effect transfer.
  Counting literal first-segment ends also fails with the earlier
  proposal to admit fork and stop as deterministic generators.

### Checks away from the theorem lists

- The [base and threaded constructor inventory](comparisons/rules.md#check-the-public-api)
  counts 123 and 116 constructors respectively. Compare side conditions
  even for the derived rules. A rule requiring two endpoint typings
  does not entail a theorem producing the second typing from the first.
- **Incompatible effect laws.** In concurrent syntax §1.5, F9 would
  compare every pair of effects on impossible inputs. With unconditional
  F5, the comparison of inhale to the unit would make inhale read-only.
  [`inhale_not_le_one`](../../../Silmaril/SSA/ConcurrentSyntax/Thms.lean#L123-L125)
  excludes this combination. The pinned Lean algebra omits F9.
  [Guarding predicate monotonicity by satisfiability](../guides/ssa-concurrent-syntax.md#corrections-after-the-pin)
  allowed an interim algebra to admit it. Decision 42 drops F9.
- [The purity remark](current.md#eec-duality-and-purity),
  [the finite-path clause](comparisons/nonblocking-paths.md) and
  [the unused lock](../guides/ssa-pool-names.md) are three claims that can
  be missed by looking only at theorem names.
- [The original corrections](corrections.md#at-the-pin) affect
  composition of runs, witnesses, simulation and syntax. Check the
  repaired statement **and** the negative example where available.
  [Coupled effects and the answer object](sequential.md#models),
  [erasable ghosts](../guides/ssa-concurrent-syntax.md), [active read-only
  invariants](comparisons/base-invariant.md) and [private resets](comparisons/implementations.md)
  give examples in which a seemingly stronger conclusion fails.
- [C1–C4 for the tree calculus](assertions.md#morphisms) have other
  answers than the historical powerset tests. Typicality fails even
  with fixed pure data and all typed heap laws when points-to varies.
  Unconditional C2 fails, while all real loop-free standard heap
  programs with two partial typings at a common contract satisfy
  typed C2. C3 depends on the grades. C4 holds at typed endpoints
  with the oracle and extensionality. General C4 fails.

## What the rules claim

### L1 and the two havoc rules

**Proved for the standard heap.** In `concurrent/equations.md`
§4.8 (759–790), exchange and absorption are rules. L1 in
`concurrent/theorems.md` (531–538) asserts their **validity**.
They must hold at every part satisfying the input. The [source
comparison](comparisons/havoc-allocation.md#what-the-pin-asserts)
relates these rules to model condition I5. The note does not claim
that deleting the rules preserves derivability.

Write `H` for exhaling and then inhaling a precise predicate `Q`.
The input entails separate parts for `Q` and the action's declared
precondition at a ghost argument, with arbitrary remainder. After
action `A`, weaken `Q` under the response binder. The same suffix
`r` may use the response. Section 4.1 requires partial typings for
both whole regions. The [semantic proofs](../../../Silmaril/SSA/ContextsComparison/Motion/Thms.lean)
use their validities. They need no separate suffix typing or size bound.

| Standard primitive | Exchange `H A r = A H r` | Absorption `H A H r = A H r` |
| --- | --- | --- |
| Read, write (including a change of value), allocation, choice | Valid | Valid |
| Free | Excluded. Dropping the guard is false in general. | Valid |

Both typed tree equality (`TEqAt`) and open-pool equality
(`PoolEqAt`) hold in each positive entry. In the
[counterexample](../../../Silmaril/SSA/ContextsComparison/FreeGuard/Thms.lean),
both orders have the same outcomes in every fixed frame. Free first
lets an observer claim **both** cells during the reset. Havoc first
always retains at least one. Even refinement from free first to
havoc first fails. The reset restores the very same value.

The [other literal laws](comparisons/contexts.md#laws) keep their own
premises. In particular, `Std.ax.havocFree` removes a reset of the
**same** cell about to be freed. `freeExhale`, `writeFree` and
`allocFree` also hold. None exchanges free with a separate reset.
The [heap laws](../../../Silmaril/SSA/Krishnaswami/Std/AxAgree/Defs.lean)
require the known cell for read and write-same and separate
preconditions for primitive exchange. The
[ghost laws](../../../Silmaril/SSA/Krishnaswami/Conc/EqLaw/Thms.lean)
retain their functionality, determinacy and availability tests.
In particular, cancellation of inhale then exhale does not license
[exhale then inhale, write-refill or havoc-write](comparisons/parallel.md#equations-in-76-and-a5).
For §4.9, [use of an equation up to havoc](comparisons/contexts.md#laws)
requires a continuation that absorbs the reset.

### Independence over the smaller Lean table

The pinned concurrent signature `Std.ax` omits both general §4.8
havoc rules. [`ActionRules.Laws`](../../../Silmaril/SSA/ContextsComparison/ActionRules/Defs.lean)
includes them explicitly. Its [soundness theorem](../../../Silmaril/SSA/ContextsComparison/ActionRules/Thms.lean)
allows either flag. The following results concern **eliminating**
those rules from derivations. They leave L1 valid.

- [Inner flag, #12672](../guides/ssa-havoc-independence.md#exact-comparison).
  One named cell defeats exchange with choice or a changing write.
  Two named cells defeat absorption with either action or free.
  The witnesses have inhabited inputs and both typings. The
  [positive cases](comparisons/havoc-derivations.md) include read,
  unchanged write, empty resets and single-cell absorption.
- [Outer flag, #12678](../guides/ssa-havoc-outer.md). Even all eleven
  exchanges and whole-lock cancellation leave those separations
  intact. A proof needs at least one of fork–join, fork–first and
  newlock–destroy. Sufficiency is open.
- [Allocation, #12673](comparisons/havoc-allocation.md).
  With a suffix typed at the split postcondition, both placements
  have derivations for at most one incoming cell at either flag
  and for any uniform finite bound at the outer flag. Refills
  have no size bound. The general test keeps the fresh address
  private. Opening the binder fails unless `Q` entails emp.
  A single unrestricted derivation in the smaller table is open.

### Check L1 through a public import

[`ValidPlacement`](../../../Silmaril/SSA/HavocValidity/Defs.lean)
compares each placement with `.after`. These
[corollaries](../../../Silmaril/SSA/HavocValidity/Thms.lean)
give the exact guard over ℕ, and both positive rules over any
infinite type of names with decidable equality. `inner_iff` checks
any inner law with its side conditions, including the pinned heap
and ghost laws. Save the example as `Client.lean`.

```lean
module
import Silmaril.SSA.HavocValidity.Thms

open SSA SSA.Ref SSA.Std SSA.HavocValidity
open scoped SSA.ProdAlg

example (f : SEOp) :
    ValidPlacement ℕ f .before ↔ f = .read ∨ f = .write ∨ f = .alloc ∨ f = .ch := by
  rw [exchange_iff]
  cases f <;> simp

example (f : SEOp) : ValidPlacement ℕ f .both := absorption f

-- Resetting the very cell to be freed is a different rule.
example {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr ℕ).parts Γ k}
    (x : Tm sig .pure Γ (.base .loc)) (r : CTm (thr ℕ) Γ k .reg) (P : CAssn (thr ℕ) Γ)
    (hs : CValidReg L (CTm.havoc (ptAny x) (.op .free x r.wk)) P)
    (ht : CValidReg L (.op .free x r.wk) P) :
    PoolEqAt (CTm.havoc (ptAny x) (.op .free x r.wk)) (.op .free x r.wk) P :=
  ((inner_iff (.ax (.pinned (.havocFree x r)))).2 ⟨hs, ht⟩).2

#print axioms SSA.HavocValidity.exchange_iff
#print axioms SSA.HavocValidity.absorption
#print axioms SSA.HavocValidity.inner_iff
```

```sh
lake build --wfail +Silmaril.SSA.HavocValidity.Thms
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh Silmaril.SSA.HavocValidity.Thms
```

### Base weakening, insertion and sequencing

There are three tests. **S2** adds a variable. **S4** substitutes a
label for a stoup and needs weakening under binders. **S13** pushes
a trailing effect through a typing. Keep the chosen contracts and
axioms fixed during each test.

| Scope | Decision |
| --- | --- |
| [Parameterized base judgment](comparisons/base-insertion.md), theory §§1.3, 1.6 | **S2 and S4 false in general.** Use the standard machine and grades, a valid weaker allocation postcondition and no region axioms. Both receiver and insertion can type totally. Only the insertion needs *both* replacement and read-only invariance. Even partial typing of the substituted region or label fails at every grade at the specified assertions. Reflexive premises suffice to defeat equation substitution too. Semantic substitution remains valid. |
| [Exact five contracts, standard effects, empty axiom table](comparisons/base-footprints.md) | **Restricted S2.** `WithFootprints.weaken` and `.substitute` cover all four judgments, allowing nested replacement. Check the producer’s input and bounds on names observed or inhaled, or use an earlier certificate. This permits active invariance and effect transfer. |
| [The same table, arbitrary derivations](comparisons/base-call-domain.md) | **S2 open.** `weakening_iff` reduces it to actual calls with compatible frames, newly visible names and a surviving private name on every run. [One bare location](comparisons/base-address-test.md) fresh for the old environment suffices to test all sorts. It can occur in the frame. Failure to finish by replacement alone is insufficient. [S4 holds](comparisons/base-insertion.md#sufficient-additional-conditions) for restricted receivers and insertions certified by `WithProducers`. |
| [One producer, no caller](comparisons/base-isolated-cell.md) | `residual_iff` reduces standard S2 to a total nonblocking trial implying the fresh-input **equation**. Distinguish an isolated private cell from a name visible in the return or through an old key. [Sufficient cases and limits](comparisons/revisions-dec16.md#choosing-a-base-proof) include code with ghost steps. |
| Two equivalent tests for standard S2 | Open an equation of [constant labels](comparisons/base-abstraction.md) or [regions with an unused generator](comparisons/base-discard-name.md) on a fresh location. Each converse implies weakening of all four judgments and follows from it. The closed equations already hold at candidate replacement sites. Negative reflection examples weaken the allocation contract. |
| [Exact built-ins with one extra action](comparisons/base-extra-action.md), Base §1.1 | **S2 and S4 fail even with a total restricted receiver and a total insertion.** Keep all built-ins. Add a second allocator `reserve` with a weaker postcondition. In #12714 the insertion is partial. In #12718 it is total. `Total.no_weakened` refutes weakening. `Total.no_region` and `Total.no_label` exclude even partial typing at any grade after insertion. Substitution of two reflexive equations also fails, despite `Total.region_valid` and `Total.label_valid`. The [standard read counterexample](../guides/ssa-base-structure.md#why-the-local-restriction-matters) instead drops the receiver condition. |
| Limits of the refutation | `WithActions` adds both general havoc rules to the 14 typed schemas of `WithHeap`. It permits all base rules, arbitrary nesting and continuations, three effect predicates and one-name replacement. Both endpoint typings must be derivable. Semantic premises as in `baseSpecs`, extra equations identifying the allocators or extra effect predicates would need a separate check. |
| [S13](comparisons/base-insertion.md#s13--effect-assumptions-and-supplied-laws), theory §6.6 | Use `ThenLaws`. Eliminating `thenLab` at an arbitrary triple of predicates also uses `Represents`. Standard heap grades supply both. An algebra in which every read-only effect is deterministic cannot represent every triple. The minimal soundness interface alone does not supply the laws of the prose. |

### S7 and eliminating a typing premise

Base §4.1 and concurrent §4.1 start with **two** partial typings.
S7 asks which can be recovered from the other. A derivation that
already requires both cannot decide that question.

- **Base.** Theory §1.8 argues for restricted forward β, including
  partial fix unfolding. Calculus §6.1 (2399–2423) and theory §8.3
  also discuss proposed eliminations. The [index by direction](comparisons/base-s7.md)
  distinguishes the asserted independence of the typings for
  `commute` and `replace` from conjectures about other rules.
  With standard effects, [five root value contractions](comparisons/base-root-beta.md)
  preserve mode and grade even with active invariance. Each reverse
  expansion has a counterexample. With the heap schemas in
  `baseSpecs`, all four forward representations preserve mode and
  grade. Unguarded total exhale-to-free fails. In the standard heap
  with an empty region axiom table, [#12677](comparisons/base-endpoints.md)
  recovers partial typings from a derivable equation. The table's
  default restriction excludes read-only invariance, including for
  forward inhale/exhale cancellation and the reverse heap rules.
  Theory §8.3 explicitly leaves these broader S7 proposals unproved.
- **Introducing value binders.** [#12719](comparisons/base-bind-beta.md)
  recovers all five reverse steps for a body obtained by substitution
  throughout the original region, including ghost assertions. Plugging
  in the actuals must undo that substitution. This includes aliases and
  unused arguments. With `Std.specs` and standard effects, `Insert.expand`
  gives the root equation and preserves the exact typing. In nested
  parallel nodes `ThroughPar.iff` transfers typing in both directions.
  It supplies no equation congruence for the parallel head.
- **Embedded λ_lab.** [Value expansion](comparisons/base-value-expansion.md)
  recovers all five reverse steps from any typing under the five
  original contracts. [Disjoint β passes](comparisons/base-fold-loop.md)
  work both ways at the same mode and grade, including active invariance.
  Under parallel composition [check thread admissibility](comparisons/base-change-exits.md)
  to transfer typing. Composite equality remains a separate judgment.
- **Fix β.** [#12684](comparisons/base-fix-beta.md) refutes both
  unrestricted directions with active read-only invariance, even
  under `Std.specs`. A total typing on one side can coexist with
  no partial typing at any grade on the other. The failures persist
  inside either thread of a base parallel head. The [restricted
  forward proof](comparisons/base-contextual-beta.md) still applies.
  [Folding](comparisons/base-fold-loop.md) also works without read-only
  invariance, for standard effects and arbitrary action and equation tables.
- **Fix naturality.** Base §6.1 suggests forward preservation.
  [#12727](comparisons/base-loop-naturality.md) refutes both
  directions with the five original contracts, standard effects and
  no region axioms. Either direction can lose every partial typing
  from a total proof, even inside either parallel thread. Both directions
  hold without read-only invariance. For diagonal recursion under
  that restriction, the [proofs](comparisons/base-s7.md#control-and-ghosts)
  return partial typings. The forward proposal with active invariance
  and preservation of totality are separate, undecided tests.
- **Fresh names.** [#12737](comparisons/base-discard-name.md) deletes
  unused generators at the head with the exact typing and equation.
  To insert one, a body typing on fresh inputs in the same mode
  suffices. Omitting read-only invariance is one way to obtain it.
  Swapping two generators can lose totality in either direction.
  Partial typing survives in the example. General partial exchange
  stays open. Deletion in parallel transfers typing without giving
  a composite equation.
- **Exhale weakening.** With a [unique strengthened footprint](comparisons/base-call-domain.md#s7-used-in-the-repair),
  `tighten` preserves mode and grade. `loosen` gives partial mode at
  the same grade. Both require determinacy of the weaker family and
  the stronger footprint on input.
- **Primitive exchange.** [#12685](comparisons/base-s7.md#independence-of-the-two-commute-typings)
  proves independence in both orientations. Allocation followed by
  choice types totally. Choice followed by allocation admits no
  typing at any exit or grade. Both initial preconditions fit and
  both orders agree semantically. Only the choice contract changes.
  Under the original five contracts this example types both ways.
- **Correction for replacement.** Section 4.10 explicitly types
  the caller at the existential producer postcondition with its
  frame. [#12679](comparisons/replace-endpoints.md) derives the
  implementation typing from that premise and the producer
  typing in any model. This refutes independence in that
  direction. [#12687](comparisons/replace-failure.md) proves the
  specification typing **independent in general**. A weaker valid
  allocation postcondition and one hidden name suffice. At the
  empty-heap exit no grade or mode works, despite agreement in all
  frames. With standard effects, the specification *does* type if
  the caller proof omits replacement or omits read-only invariance.
  The Lean constructor takes the two whole-region typings. Keep
  the separate caller premise when testing the printed claim.
- **Threaded.** The [complete index in #12689](../guides/ssa-thread-s7.md)
  partitions `CDer`, `CLaw` and `Std.ax`. Each direction reports
  rule exclusions, mode, grade and counterexamples. A question mark
  leaves that test unresolved. For the partial safety question in
  `concurrent/theorems` (203–220), a typing at *any* grade suffices.
  For an inner law `inner_right_iff` and `inner_left_iff` recover
  the original grade once the desired mode is possible.

| Threaded S7 test | Decision |
| --- | --- |
| Restricted inversion | With the stated structural hypotheses, stoup and fix β contract. Arrow β preserves the predicates and can change the effect. Allowing effect transfer in the target recovers the original grade. Product-label η works both ways. Sum η and input-local rewriting can lose all typings in either direction. |
| Thread laws | Delaying detach preserves mode and grade with the inversion rules. Advancing it before a join that supplies its handle fails. Either direction of fork–join can lose every partial typing. The contraction witness starts **partial**. Ordering two joins or two acquires can matter in either direction. |
| Whole-lock cancellation | Contraction can lose all typings. Expansion can fail in total mode and exact grade can fail in either mode. Keep these tests separate from the two-typing equation rule. |
| Embedded λ_lab | One standard partial typing suffices for the basic equations without pure uniformity. One **total** typing suffices for full equality. The columns with missing converses for ghost continuations, naturality, diagonal and fresh or concurrent exchanges concern stronger or explicitly unanswered questions. |

### S11 and T4

Base [S11](assertions.md#refinement) is soundness of `eq-effect`
for fixed-frame agreement under the model laws. In the threaded
calculus [S11 is T4](../guides/ssa-thread-s7.md#s11-and-t4).
The syntactic transfer rules take an inner equation and an
**already typed** recipient. They preserve its mode. Label refinements
must agree after grade erasure.

[Standard mixed soundness](../guides/ssa-outer-soundness.md) interprets inner
equations by typed tree equality and outer equations by open pool
equality. The former preserves promises. For the latter, sequential
denotations and `AdmitsEmptyTokens` at every relevant input suffice.
In general the outer whole-lock round trip loses each of read-only,
determinism and nonblocking. `roundTrip_not_inner` excludes an inner
proof on inhabited contexts. `ThreadS7.round_trip_iff` identifies
the derivable grades in either mode. This refutes pool equality as
a general effect-transfer principle without compromising T2 or T3.

The [fork–join example in T4](coverage/concurrency.md#new-results)
also separates the two flags. `ConcurrentAudit.Fork.outer` gives
the derivable equation. At empty input the serial stoup let has
unit grade. Checking the join on the fresh handle rules out all
three promises, including nonblocking, despite the equality.
`Fork.no_inner` rules out using this equation for inner transfer.

### Base §1.9 branch, arrow and reset

[#12686](../../../Silmaril/SSA/BaseRuleRepair/README.md#branch-arrow-and-reset)
accounts for the intermediate terms in proof §1.9 (234–292).
The following results allow all base inference rules. The names
are in `SSA.BaseRuleRepair`.

| Equation | What §4.1 or the rule supplies | What the proof supplies |
| --- | --- | --- |
| Select a branch | Known injection on the precondition, original case and substituted branch typings. | `change_case` types the case with the changed scrutinee at the original mode and grade. With standard effects, `select_left` and `select_right` also recover the substituted branch. |
| Arrow extensionality | Equation between the jumps, both jump typings and both label typings. | `eta` constructs both expansions. With standard effects on the heap and an empty region axiom table, `arrow_iff` needs only the label typings given the equation. |
| Weaken a reset | Precision of `Q`, entailment `Q' ⊢ Q`, the old absorption equation and its two typings, and typing of the new reset. | `ignores_weaken` derives the client's typing at the stronger assertion and uses `absorb_entry` without weakening the client under a binder. [#12694](../../../Silmaril/SSA/BaseRuleRepair/Reset/Thms.lean) reduces the algebraic hypothesis to preservation of two closed grades under two unit binders. Use `ignores_weaken_units`. Effect substitution suffices via `unit_grades`. Standard effects supply both. |

**Other §1.9 equations.** The [local rewrites](comparisons/rules.md#base-equations-and-soundness)
include dead read, forwarding across an action, dead block, known
read, same-value write and allocation/free. For a derivation *from*
the ghost representations, `alloc_free_via_new` takes the continuation
typing under a location binder. Allocation/free itself is already
a heap schema in the text. [Use up to a reset](../../../Silmaril/SSA/RuleCorrespondence/Reset.lean)
requires the continuation to absorb that reset. With the endpoint
typings, stoup lets avoid a typing of the fully inlined receiver.
The [dead-store rule](../../../Silmaril/SSA/RuleCorrespondence/Derived.lean)
requires the equation at **all** contents beside the fixed frame.
[#12723](../guides/ssa-dead-store-premise.md) checks the withdrawn
single-value premise semantically. At zero, havoc changes no exit
under any fixed frame. Writing one loses the second exit even though
both paths restore zero. Soundness excludes a derivation of the
conclusion. The example does not derive the old premise syntactically.

### Base §1.9 record equations

**Unrestricted derivability is open.** Base §4.11 and theory §1.9
claim that two equations at label entry records imply the equation at
their meet, and that a witness absent from both labels and their
stoup can be hidden in the entry record. The meet unions domains
at each arrow. The [semantic equivalences](../../../Silmaril/SSA/RuleCorrespondence/Labels.lean)
and the endpoint **typing** rules hold. The hard step in proof §1.9
applies a label **equation** under a fresh argument binder.

| Route | Sufficient premises or obstruction |
| --- | --- |
| [Transport at the arguments](../../../Silmaril/SSA/BaseRuleRepair/README.md#equality-at-a-meet-or-an-existential-record) | Supply the typed premises under the argument binders to `meet_entries` or `hide_entries`. No algebraic law is needed. Name-free entry arguments with effect substitution also suffice. `pointwise_failure` and `witness_failure` refute the intermediate jump for a weaker allocation contract. In those examples the **final** equations still follow. |
| [Separate the two domains](../../../Silmaril/SSA/BaseRecordEquality/README.md#meet-without-transporting-the-premises) | `meet_covered` routes each input to a side by an equivariant selector. Opposite selections cannot fit inside the same whole. Precision of the union or pointwise comparability suffices. The clients may use every rule. |
| [Recover the argument](../../../Silmaril/SSA/BaseRecordEquality/Argument/Thms.lean) | After union or hiding, any two admitted parts of one whole must determine the same entry argument. With effect substitution and a read-only grade, `meet_recoverable` permits crossings and `ex_recoverable` permits arbitrary witness sorts. Neither client needs to be read-only. |
| [Test a proposed refutation](../../../Silmaril/SSA/RecordObstruction/README.md) | With effect substitution, failure of meet is equivalent to failure of hiding a **binary** witness for the same labels. A failure requires some path between exclusive inputs, joining parts that fit inside a common whole at fixed environment and argument. Labels can still be equal when such a path exists. Arbitrary witnesses have not been reduced to binary ones. |
| [Reduce to one entry](../../../Silmaril/SSA/RecordSaturation/README.md) | In any model, close the domains under framing and change exits with typed endpoints. Under the standard table, `base_failure_iff` reduces hiding to one arrow, an unrestricted exit and one of four base sorts. `residual_iff` discards environment–argument pairs covered by witnesses exposing the argument names. `heap_meet` and `heap_ex` prove both equations for loop-free real labels over the four heap actions. |
| [Rule out an allocator test](../../../Silmaril/SSA/BaseInsertion/Signature/RecordTests/README.md) | Keep the five contracts and add `reserve` with a weaker postcondition. With no region axioms, a sound pointwise redirect must target a name in the old environment. In sequential data contexts this is sufficient and every such test passes at both conclusions. This does not decide derivability or rule out term-dependent tests. |
| [Returning recursive labels](../../../Silmaril/SSA/ReturningRecords/README.md) | Both programs use only real heap code without scheduler choice. One must admit a return at each enabled input. Arbitrary premise derivations suffice. With choice, equal outcomes can fail to give a derivable equation even for total programs. |
| [Induction on label proofs](../../../Silmaril/SSA/RecordDerivations/README.md) | Use `meet` without outer cuts, uniqueness or simulation, or `meet_record` with unrelated cuts through structural and record rules. For hiding, `Scoped` allows every loop rule with a check at cuts. |
| [Witness-dependent cuts](../../../Silmaril/SSA/WitnessCuts/README.md) and [independent loop proofs](../../../Silmaril/SSA/WitnessCuts/Binary/README.md) | For outer congruence paths, check nonallocating second operands of exposed lets and fixes on both endpoints for hiding, either endpoint for meet. Separate meet rules match uniqueness candidates or simulation squares. |
| [Recover hidden argument names](../../../Silmaril/SSA/WitnessPackets/README.md) | For each environment and argument, either all minimal heaps have a witness supplying the missing names, or each admits witnesses covering every required set of spare keys. Use `ex_of_basis` for arbitrary derivations. |
| [Use certified weakening](../../../Silmaril/SSA/BaseRuleRepair/Footprints/Thms.lean) | For `Std.specs` and standard effects, the following corollaries use #12695 at the binders of #12690. Entry arguments and witnesses can carry names. No disjointness of entry domains or uniform bound on their size is required. |

The following client combines different certificates for the two
equations. Save it as `Record.lean`.

```lean
module
import Silmaril.SSA.BaseRuleRepair.Footprints.Thms

open SSA SSA.Ref SSA.Std SSA.BaseRuleRepair
open SSA.BasePreservation.Escape (Proven)
open SSA.BaseStructure.Standard.Footprints (WithFootprints)

variable {Γ : Ctx sig} {l k : sig.LTy} {L : LTyR (model ℕ) Γ l}
  {t u : RTm (model ℕ) Γ l (.lab k)}

-- Reuse a live-name proof for just one of the two entry domains.
example {M N : LTyR (model ℕ) Γ k}
    (d : WithFootprints (.eqLab L t u M)) (e : BasePreservation.Live.Tracked (.eqLab L t u N)) :
    Proven (.eqLab L t u (M.meet N)) :=
  meet_footprints d (.previous e)

-- The assertion can depend on a location hidden from both programs.
example {B : LTyR (model ℕ) (.base .loc :: Γ) k}
    (d : WithFootprints (.eqLab L.wk t.wk u.wk B)) :
    Proven (.eqLab L t u B.ex) :=
  ex_footprints d

#print axioms SSA.BaseRuleRepair.meet_footprints
#print axioms SSA.BaseRuleRepair.ex_footprints
```

```sh
m=Silmaril.SSA.BaseRuleRepair.Footprints.Thms
lake build --wfail +$m
lake env lean -DautoImplicit=false -DwarningAsError=true Record.lean
lake env leanchecker --fresh $m
```

### From weakening to record equations

The [protected-name corollaries](../../../Silmaril/SSA/BaseRuleRepair/Protected/Thms.lean)
use the five standard contracts, empty equation table and standard effects.
Use `meet_supported` and `ex_supported` with [certificates for the
individual proofs](comparisons/base-protected-names.md). For arbitrary
proofs, `meet_of_fresh` and `ex_of_fresh` take the **open** comparison in
[`IsolatedCell.residual_iff`](comparisons/base-isolated-cell.md).
The implication goes from S2 to both record rules. No converse follows here.

Save as `ProofRoute.lean` and run the preceding commands with
`m=Silmaril.SSA.BaseRuleRepair.Protected.Thms` and this filename.

```lean
module
import Silmaril.SSA.BaseRuleRepair.Protected.Thms

open SSA SSA.Ref SSA.Std SSA.BasePreservation SSA.BaseRuleRepair
open Escape (Proven)
open ProtectedNames (Supported trial)

variable {Γ : Ctx sig} {l k : sig.LTy} {L : LTyR (model ℕ) Γ l}
  {t u : RTm (model ℕ) Γ l (.lab k)} {Y : sig.Ty} {B C : LTyR (model ℕ) (Y :: Γ) k}

-- Hide a witness locally, with no assumption about other producers.
example (d : Supported (.eqLab L.wk t.wk u.wk B)) :
    Proven (.eqLab L t u B.ex) :=
  ex_supported d

-- Conditionally meet the two records in the witness context, then hide the witness.
example (compare : ∀ Δ (p : Parameters.Code ℕ Δ), ProducerTest.Escaping p →
    IsolatedCell.Remaining p → Proven (trial p) → Proven (ProducerTest.fresh p))
    (d : Proven (.eqLab L.wk t.wk u.wk B)) (e : Proven (.eqLab L.wk t.wk u.wk C)) :
    Proven (.eqLab L t u (B.meet C).ex) :=
  ex_of_fresh compare (meet_of_fresh compare d e)

#print axioms SSA.BaseRuleRepair.ex_supported
#print axioms SSA.BaseRuleRepair.meet_of_fresh
#print axioms SSA.BaseRuleRepair.ex_of_fresh
```

### Base §1.9 simulation with a decreasing variant

**Proved with the §4.1 endpoints.** Compare theory §1.9 (318–339),
proof §§1.8–1.9 (212–292) and calculus §§4.6, 4.11. The reference to
numbered premises in §4.11 is ambiguous. [#12681](../../../Silmaril/SSA/BaseRuleRepair/README.md#simulation-with-a-variant)
takes both the second body typing and the commuting square, as the
proof uses both. The square says that changing entry before a round
of the first body agrees with changing entry after a round of the second.
The first body decreases in an equivariant well-founded relation.
The common exits and the change of entry each have a partial typing.

| Which typings? | Decision in the original base calculus |
| --- | --- |
| Two endpoints of the contracted square and the right endpoint of the conclusion | Required by the two-typing convention. Use `variant` or `variant_ungraded` for arbitrary models and effects. The decreasing-body premise already gives the left endpoint. |
| Change of entry applied to the second projection | `project_lab` derives this with its grade and mode intact. |
| Second loop after unfolding and first body after plugging in the competitor | `variant_let` uses stoup lets. The final equation follows without the old intermediate `unfold'` and `plug` typings. [#12690](../../../Silmaril/SSA/BaseRuleRepair/Inlining/Thms.lean) refutes **both** inlined typings in one standard instance with the premises and final endpoint. The simulation equation still holds. |

For the standard heap and effects with an empty region axiom table,
[#12677](comparisons/base-endpoints.md) extracts both partial typings
from any derivable label equation. This leaves **one further endpoint
check** after the loop data and the square. Use
[`variant_iff`](../../../Silmaril/SSA/BaseRuleRepair/Criteria/Thms.lean)
when the grades on the loop data match. Use
[`variant_ungraded_iff`](../../../Silmaril/SSA/BaseRuleRepair/Ungraded/Thms.lean)
when they were chosen independently. In the latter test the right side
must type at the stated assertions with effect promises erased on both
stoup and exits. This is necessary and sufficient. It does not decide
whether the loop data themselves imply that typing.

Here `Proven` selects `Std.specs ℕ` and the standard effects.
The exits were typed against `K'`, while the loop bodies expect `K`.
Only their assertions must match. `same` checks this after erasing
the grades. Use `.mpr` to build the equation from the right typing
or `.mp` to extract the erased typing. Save this example as `Variant.lean`.

```lean
module
import Silmaril.SSA.BaseRuleRepair.Ungraded.Thms

open SSA SSA.Ref SSA.Std SSA.Nom SSA.BaseRuleRepair
open SSA.BasePreservation.Escape (Proven)

variable {Γ : Ctx sig} {l k j j' : sig.LTy} {O : sig.Ty}
  {L : LTyR (model ℕ) Γ l} {K : LTyR (model ℕ) Γ k} {J' : LTyR (model ℕ) Γ j'}
  {N : LTyR (model ℕ) (O :: Γ) j}
  {s : RTm (model ℕ) Γ l (.lab k)} {t : RTm (model ℕ) Γ (.prod k j) (.lab j)}
  {t' : RTm (model ℕ) Γ (.prod k j') (.lab j')} {h : RTm (model ℕ) Γ j' (.lab j)}

example (ρ : (model ℕ).ty O → (model ℕ).ty O → Prop)
    (hρ : ∀ (π : FinPerm ℕ) m n, ρ m n → ρ (π • m) (π • n)) (wf : WellFounded ρ)
    (smaller : Proven (.lab .part (.prod K.wk (N.lower ρ hρ)) t.wk N))
    {K' : LTyR (model ℕ) Γ k} (same : K'.set .none = K.set .none)
    (exits : Proven (.lab .part L s K'))
    (body : Proven (.lab .part (.prod K J') t' J'))
    (entry : Proven (.lab .part J' h N.ex))
    (square : Proven (.eqLab (.prod K J')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') N.ex))
    (right : Proven (.lab .part L (h.ssubst (.fix s t')) N.ex)) :
    Proven (.eqLab L (.fix s t) (h.ssubst (.fix s t')) N.ex) :=
  (variant_ungraded_iff (Sg := specs ℕ) (fun _ _ _ _ bad => bad) ρ hρ wf
    (erase smaller) (same ▸ erase exits) (erase body) (erase entry) square).mpr (erase right)

#print axioms SSA.BaseRuleRepair.variant_ungraded_iff
```

```sh
m=Silmaril.SSA.BaseRuleRepair.Ungraded.Thms
lake build --wfail +$m
lake env lean -DwarningAsError=true -DautoImplicit=false Variant.lean
lake env leanchecker --fresh $m
```

### Lock claims in the two schedulers

| Pinned passage | Decision |
| --- | --- |
| Parallel §§8.1, 8.7–8 | The finite context excludes creation, passing and hiding. The [§8.8 pool proposition](../../../Silmaril/SSA/RetainedNames/README.md) uses supported trees and posts, designated transfers and local triples for **every** initial set of known names. The [whole-thread comparison](../../../Silmaril/SSA/RALockTranslation/README.md#agreement-for-whole-threads) has extra hypotheses for reflection. Allocation before acquisition can defeat the local converse without refuting the pool proposition. |
| Parallel §9.4(c,d) | [Proved](comparisons/ra.md#three-lock-interfaces) for action triples, a critical section with a fixed-domain guard and stepwise parallel safety under the registry and support hypotheses. An unrestricted nominal registry is a proposal. [#12666](../../../Silmaril/SSA/RALockRegistry/README.md#one-family-for-each-view-name) refutes the all-keys construction with discrete free flags and the original shared post. A free entry's footprint must be public. |
| Threads §§3–4.2 | [#12671](../../../Silmaril/SSA/RALockRegistry/README.md#dynamic-locks-in-the-standard-pool) covers actual creation and destruction in the dynamic standard RA table. Require `SafeD`, well-formed memory, a current root view on the owned part and a reservation covering the root and live heap support. `closed_exit` preserves binders, reply, live heap and the main outbox part for posts monotone in known names. `supported_correct` gives the framed, knowledge-independent contract for a finitely supported consequence. |

These are partial-correctness and safety results. They permit blocking
and divergence and do not identify the two schedulers.

### Sequential implementation maps

For base §7 and theory §§7.1–2, choose the judgment before choosing
the theorem. [H1–H4 with different signatures](comparisons/data-implementation.md)
use equivariant bijections at the images of the sorts and the same
state algebra. Keep the heap and fresh primitives, name embedding
and ghost formers. Different source sorts can share an image.

| Goal | Evidence to supply | Conclusion |
| --- | --- | --- |
| Carry a derivation forward (H1, exact H2, H3) | `Rules` checks contracts or total bodies at each argument and ghost, effect operations and predicates, exact substituted axiom images, fresh exchange and thread admissibility. | `Rules.preserve` returns a target `Der` for any of the four judgments. [Images only up to havoc](comparisons/implementations.md#equations-after-a-private-reset) need additional recovery in the client. |
| Interpret a source theory (H4) | Build `Image.reduct`. For the open contract of each installed call, check totality and nonblocking. With the rule obligations and sequential source axioms, check both sides for safety on the framed precondition. | `Values.model_iff_safe` makes this last check necessary and sufficient for `ValidModel`. Global action attributes and any additional I3–I7 laws remain obligations on the implementation. |
| Validate one rewrite in the reduct | Exact target proof, valid target model, sequential source endpoints and their framed safety. | [`Values.validate_region` and `validate_label`](current.md#validate-a-sequential-rewrite-across-signatures) give a semantic source equation. No source proof table is required. |

The step of a translated action faults in the reduct if the body can
fault, can diverge or has no exit. Ghost steps bypass this collapse.
On safe source inputs `tree_out` compares outcomes including possible
divergence, the final state and the restricted reply. It requires
target equivariance, no invention and W1. Inhale is allowed.
These observations do not compare interleavings or prove progress.

## Release checklist

These checks concern the library. The statement audit below also
tracks derivability, counterexamples and corrected premises.

- [x] **Source coverage.** Keep the notice, hashes, source paths,
  heading ranges and pinned public names stable. Keep changes at
  [418a92e](../guides/ssa-krishnaswami-dec16.md) and
  [b387723](corrections.md#history-frames-and-erased-results-at-b387723)
  on 16 December 2026 separate. Their history model distinguishes
  [public and raw observations](../../../Silmaril/SSA/RAVPool/README.md).
  [Private initialization](comparisons/ra-programs.md) compares
  closed non-atomic programs after hiding the marker and initial write.
- [x] **Importability.** [Build the public examples](current.md#check-the-public-imports)
  with warnings fatal, check the transitive axioms and replay new
  statements. Use the [dated instructions](checks.md) to reproduce
  the pinned kernel results.
- [x] **Usable comparisons.** The [model and language index](#public-interfaces)
  identifies the input certificates, judgment and observations.
  It covers direct and institutional CSL and distinguishes one-way
  preservation from reflection for the specified translations.

### Outstanding statement checks

**One outstanding proposition in this checklist, with two conclusions.**
Base §4.11 and theory §1.9 (318–339) assert derivability of the
[final record equations](#base-19-record-equations). Each premise
includes both partial endpoint typings under §4.1. Both conclusion
typings and semantic equalities hold. What remains is a derivation
from arbitrary premises or a counterexample excluding every derivation.

| Conclusion | Exact failure test for the standard heap |
| --- | --- |
| Meet of the two entry records | At a fixed context, `meet_failure_iff` reduces failure to hiding a binary witness at a single entry and exit. |
| Hide an existential witness | Over all contexts, `base_failure_iff` suffices. Test a location, stored value, thread id or lock at one entry with an unrestricted exit. |

The [single-entry tests](../../../Silmaril/SSA/RecordSaturation/README.md#an-exact-test-under-the-five-standard-contracts)
use `Std.specs` (read, write, allocate, free and scheduler choice),
`HeapTypicality.effects` and the empty region axiom table. They
allow all 123 inference rules. [Minimal heaps](../../../Silmaril/SSA/RecordBasis/README.md)
suffice for both tests. For meet use disjoint predicates on the remaining
heaps. For hiding keep one orbit of witnesses per minimal input.
A failed intermediate weakening or
a failed proof strategy alone cannot refute either conclusion.

### Decisions since the previous checklist

- **Powerset §7.1, S2–S4 (1316–1332) proved** for a single finite
  equation proof with the full predicate oracle. [#12728](../guides/ssa-powerset-structural.md)
  needs substitution-stable leaves for weakening and value substitution.
  Stoup substitution needs a fixed ghost sort per instruction and
  permits structural frames with arbitrary leaves. This includes
  the four heap contracts and seven heap schemas.
- **Base §7, H1–H4 proved under the [implementation conditions](#sequential-implementation-maps).**
  [#12725 and #12735](comparisons/data-implementation.md) cover the
  change of sorts and the safe-input comparison.
- **Old dead-store criterion refuted.** [#12723](../guides/ssa-dead-store-premise.md)
  checks the example in proof §1.9 (284–292) and base §9 item 12.
- **Thread monad §§2–3 corrected.** The [early bounded functor](../guides/ssa-nominal-resumptions.md)
  is accessible and admits final parameter coalgebras. Its specified
  sequencing fails left unit. With an inhabited part space,
  individually invariant families preclude cartesian strength for
  any monad operations. Without a bound, a neutral part precludes
  accessibility and finality. The [coproduct theorem](../guides/ssa-nominal-resumptions.md#the-corrected-coproduct)
  takes a lawful complete Elgot base and finality at every parameter.
  Accessibility or a bounded display suffices. Its universal
  property uses iteration-preserving monad morphisms and imposes
  no strength condition.

A [comparison for a group of notes](#claims-in-the-28-notes) is a
human reading of the claims. The reproducible inventory checks
1,009 intervals and 29,356 lines, including the note keys above.
It cannot certify correspondence of every sentence with Lean. Keep
proofs, explicit counterexamples, extra hypotheses and untested
directions distinct when closing a row.

### Ownership tests in the standard heap

**Proved in [#12680](comparisons/heap-ownership.md).** Three comments
in the pinned Lean development assert specific failures of A5 without
ownership. Import `Silmaril.SSA.HeapOwnership.Thms` for
`SSA.HeapOwnership.write_not_refNom`, `exhales_not_refNom` and
`havoc_not_refNom`. Each refutes `RefNom` in the indicated direction
and hence `AgreeNom`. These are process observations. The
[positive laws](comparisons/parallel.md) retain their ownership premises.

| Source claim | Minimal test and observation |
| --- | --- |
| [Eliminate an unowned write](../../../Silmaril/SSA/Krishnaswami/Std/HeapAlong/Defs.lean#L36-L41) | Start at the empty part with a stationary frame holding a cell at 1. Writing 1 can exit with the frame intact. Writing 0 then 1 cannot match the exit. `Std.write_stay` constrains the first step. |
| [Exchange two exhales](../../../Silmaril/SSA/Krishnaswami/Par/GhostAlongComm/Defs.lean#L33-L40) | Use exact cells at distinct keys and own only the first. After releasing it the environment can take that cell as its frame. Exhaling the absent cell first cannot cover the second observer state. Keep both families determinate. |
| [Remove havoc before exhale](../../../Silmaril/SSA/Krishnaswami/Par/GhostAlongHavoc/Thms.lean#L22-L26) | Start with a cell at 0. The weaker family accepts any contents and the stronger requires 1. Exhale of the weaker family permits the same frame change. Havoc of the stronger followed by exhale of the weaker cannot match it. Retain determinacy and entailment. |

The [three release failures](../../../Silmaril/SSA/SeparationComparison/Release/Thms.lean)
use a similar observer for different equations. The [RA overwrite test](comparisons/ra-overwrite.md)
observes histories. The [base exhale test](../../../Silmaril/SSA/GhostWitnesses/Order/Thms.lean)
observes escaping names. Neither test decides these moving-frame claims.

### Questions distinct from these obligations

- **Standard-only S2 and S4.** The [extra-action counterexample](comparisons/base-extra-action.md)
  refutes the uniform claim for typed heap equations. It does not use
  just the five primitives of `Std.specs`. To test S2 there, keep the
  empty equation table and use the [single producer test](comparisons/base-isolated-cell.md).
  For S4 retain the receiver restriction and allow an arbitrary insertion.
  [Changing the replacement rule](comparisons/base-parameters.md)
  gives a different calculus.
- **Conjectures with a specified test.** General threaded S8,
  uniform M9 derivability and I9-only M8 derivability have negative
  answers. The [standard partial outer S8](../guides/ssa-heap-exchanges.md)
  and [fixed-table M9](comparisons/standard-reset.md)
  are narrower questions. [Restricted M8 validity](../guides/ssa-finite-exchange.md)
  uses an ownership and exchange certificate. Other variations
  include [standard pool feedback with infinite ghost choice](../guides/ssa-local-divergence.md),
  [standard-only context representation](comparisons/contexts.md)
  and [pool-only determinism](../guides/ssa-deterministic-rule.md).
  These cannot reopen an unrestricted statement already refuted.
- **Language coverage.** A single theorem preserving and reflecting
  every historical native equation, execution and memory effect would
  fail on existing counterexamples. A wider translation needs a
  specified repaired relation for each native grammar and fork, a
  lowering for the admitted MLIR dialects and an observation of
  interference. Extending the Sail adapter to arbitrary resource
  lifetimes, waits and schedules requires fresh progress and
  permission proofs. Agreement up to the first conflict leaves
  contextual refinement with reachable UB separate.
- **Smaller signatures and new schedulers.** The [havoc independence
  tests](#independence-over-the-smaller-lean-table) and proposals
  to change the [parallel lock registry](#lock-claims-in-the-two-schedulers)
  have separate decisions above.
- **Future designs.** Divergence-sensitive equality with escaping
  children, an order exposing deadlock, a greatest order for
  overlapping peers, full DKL adequacy, linear value contexts,
  changing the scheduler and a new finitary assertion oracle would
  change the model, language or test. Powerset §3.2 leaves the
  expected sufficiency of E1–E5 provisional. [Finite typing and
  inversion](coverage/models.md#lab-assertions-ideas-and-lab-assertions-powerset)
  under these laws leave the corresponding equation calculus separate.
