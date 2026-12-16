# SSA-v2 · current coverage

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)
wrote *ssa-v2*. The reference stays at
`80df7eaef18731316a51ccf036a32b6eb662b033`.
For the earlier λSSA see [Jad Ghalayini and Neel Krishnaswami](papers.md).
This page tracks Silmaril comparisons against that fixed text.

**Working with concurrent programs?** Choose the premise you have.

| Starting point | Guide and result |
| --- | --- |
| A model with designated choice, location, thread and lock types | [Indexed signatures at `311db28d`](krishnaswami-designations.md) and conversions from the [earlier calculus](krishnaswami-run-safety.md). |
| A read-only effect on the first segment | [K3](run-invariance.md) retains the entry token. Both assertions may inspect its lockset. [Direct typing](specified-runs.md) includes inner equation-to-effect transfer for lifted specifications. |
| A partial triple on whole runs | [Decision 69 and the exact test for strengthening posts](comparisons/partial-locksets.md). In the [released calculus at `e12336bd`](krishnaswami-stage-ops.md) the partial rule requires the added assertion to ignore the lockset. |
| A stronger guarantee for a base action | [Transport the typing or equation at its original grade](comparisons/action-grade-bound.md). If only action grades change, allow region effect weakening. X1 fails for arbitrary rule sets. |
| A typed SC context and an inner equation or a proof of run equality | [Scheduler outcomes, including blocking](comparisons/scheduled-contexts.md), with [lifted operation specifications](krishnaswami-op-specs.md). No restriction on the context’s rule set. |
| An outer SC equation | [Guarded equations](comparisons/guarded-equations.md) preserve all five observations, including joint deadlock. The [determinacy extension](comparisons/outer-equations.md) includes outer `det`. Unrestricted acquisition exchange fails even for typed regions. |
| A one-way SC comparison | [Frame it or forget names](comparisons/run-order-da1f1f58.md), or [reverse it below a run-total deterministic base tree](comparisons/deterministic-pools.md), including fresh allocation. |
| A program mixing atomic and ordinary operations | [Strong SC ⊆ RA ⊆ SC♭](comparisons/mixed-sc-bounds.md) for successful behaviors on consecutive histories with no reachable RA fault. The guide tests when strong SC is exact for CAS. |
| An RA stage with a memory erasure | [Run refinement and RA erasure at `38a3f6c3`](krishnaswami-erasure.md). Use `xPart` for safety. At the atomic stage, observable assertions must be closed under dropping cells. |

For Krishnaswami’s later proofs use the guides to
[marked terms and ownership at a view](comparisons/revisions-dec16.md),
[shared CAS and erased equations](comparisons/dec16-latest.md),
[reusing an atomic triple](comparisons/protocols-1e57f9a6.md),
[CAS locks and counter retries](comparisons/cas-use-23870e57.md) and
[message passing and pool refinement at a2ebf544](comparisons/refinement-a2ebf544.md).
The last comparison explains which return posts survive refinement
and why even observing deadlock leaves private names hidden.
For decision 67, the G and H tests and the scope of atomic relabelling,
use [partial triples and deadlock at e62cbca4](comparisons/refinement-e62cbca4.md).
For the [CAS resource bound and the read before join](comparisons/resource-bounds-5f29657e.md),
see the comparison at `5f29657e`. It also covers the new proofs on runs.
At `865fa836`, Krishnaswami withdraws that race example and proves
[frame and fork on SC runs](comparisons/pool-rules-865fa836.md).
The guide compares the two union proofs, gives a live-stop test and
explains decision 68 on heap-only observation.
For [B3 and B4a at `146c6de8`](krishnaswami-syntax.md),
import `Silmaril.SSA.KrishnaswamiSyntax.Thms`. Use `SSA.Interpreted`
for Krishnaswami’s calculus over interpretations and its SC and RA
models. This revision precedes the guard on observation.
For [actions, ghost observations and loop invariants at `2920f0f3`](comparisons/interpreted-actions-2920f0f3.md),
start with the SC run rules and the decision 68 comparison. The
[closed SC-to-RA theorem](comparisons/closed-over.md) applies to
non-atomic programs with a current owned view.
For [guarded observation, sequencing and iteration at `899e2461`](krishnaswami-guarded.md),
import `Silmaril.SSA.KrishnaswamiGuarded.Thms`. See the
[worked typing](../../../tests/ssa/krishnaswami/GuardedObserve.lean)
in `SSA.Guarded.Ref` and the [independent synchronization rules](comparisons/synchronization-899e2461.md)
for continuations valid on runs.
For [the order on valid runs at `d5ca7124`](comparisons/run-order-d5ca7124.md),
learn when a fault-free comparison preserves a triple. The guide
also covers Krishnaswami’s pool rules J7–J8 and observations after
an atomic lock exchange.
On the two-sided fault-free domain, use
[framing and forgetting names](comparisons/structural-order.md),
[the eight handle laws](comparisons/handle-order.md) or
[the fifteen thread axioms on regions](comparisons/thread-axioms.md).
Fourteen axioms retain their original premises. Exchanging acquisitions
needs a guard to preserve joint deadlock.
[When fault freedom gives run validity](comparisons/run-domain.md)
explains the role of child returns and the separate
[three-thread obstruction to replacement](comparisons/intermediate-fault.md).
For atomic RA pool safety, choose [guarded](comparisons/mixed-derivations.md)
or [designated typings](comparisons/mixed-designations.md). The latter
allows independent base and thread designations. Both give partial safety.
For [moving equations across signatures](comparisons/designations-311db28d.md),
use `Silmaril.SSA.Designations.Thms`. The guide compares the signature
parameters at `311db28d` and [two ways to obtain a run triple](comparisons/designations-311db28d.md#what-changed-for-concurrent-programs)
at `1df3cb17`.
This page takes precedence over the [dated questions](README.md#outstanding-comparisons)
where the two differ. The [source indices](README.md#find-a-result)
and [kernel replay totals](checks.md) retain their original cutoffs.

The [latest decisions](#decisions-from-the-text-audit) supersede
the corresponding open questions in the earlier tables.

**Start here**

- [Decisions since the replay](#changes-since-the-historical-matrix)
- [Evidence by note and claim](release.md#claims-in-the-28-notes) and
  [the finite release checklist](release.md#release-checklist)
- [Model and syntax APIs](release.md#public-interfaces),
  [three worked clients](clients.md) and [independent import tests](#check-the-public-imports)
- [Check a rewrite across signatures](#validate-a-sequential-rewrite-across-signatures) with a target derivation
- [Validate a native rewrite](acceptance.md) for recursive MLIR or
  a total threaded heap program

## Changes since the historical matrix

Public main through [`6da08fa53a`](https://github.com/hiloopai/silmaril-lean/commit/6da08fa53a527a4d2b9923b696c8b3192136ebdc),
16 December 2026, plus the [record corollaries](release.md#from-weakening-to-record-equations)
and [deterministic unit theorem](comparisons/revisions-dec16.md#one-outcome-for-a-deterministic-unit).
The starting point is the **evidence cutoff**
`bb9e1c6` in [#12621](https://github.com/hiloopai/silmaril-lean/pull/12621).
The cutoff precedes the merge of that guide. The numbered
[import tests](current-api.tsv) cover 125 merged proof PRs.
The earlier checks of [360 names](https://github.com/hiloopai/silmaril-lean/blob/d8f664f9c0474645416b137479ac83f52fdd1fc3/docs/projects/compilers/ssa-v2/current.md),
[400 names](https://github.com/hiloopai/silmaril-lean/blob/a74a59c11938f2dadd8fac6ca927e70c3ce40fa1/docs/projects/compilers/ssa-v2/current.md),
[512 names](https://github.com/hiloopai/silmaril-lean/blob/bb55b36f3311cd5135f8f317391a08d2fff109e9/docs/projects/compilers/ssa-v2/current.md)
and [841 names](https://github.com/hiloopai/silmaril-lean/blob/e420ddf5737a5484f6bb115f54d9f774badfbe9b/docs/projects/compilers/ssa-v2/current.md)
are reproducible at their own revisions.

### Decisions from the text audit

**Two final equations remain open in the release checklist.** Base
§4.11 and theory §1.9 say that label equations extend to a meet of
entry records and allow hiding an existential witness. Both conclusions
are semantically valid. The [remaining test](release.md#outstanding-statement-checks)
concerns syntactic derivability. The later concurrent calculus
takes both as rules. For the base calculus with the five standard
contracts, [one fresh-address comparison](release.md#from-weakening-to-record-equations)
would imply both. Individual proofs can use protected names today.

| Test | Result at this revision |
| --- | --- |
| [Base S4 and S13](release.md#base-weakening-insertion-and-sequencing) · #12692, #12698, #12714, #12718 | **S4 refuted even with two total premises.** The first test weakens allocation. The second retains the exact built-ins, adds one allocator and admits the 14 typed heap and two havoc rules. Even with a restricted receiver, no partial typing or equation survives at the specified assertions. Weakening (S2) also fails there. S13 uses sequencing laws and, for arbitrary label grades, representability. |
| [Base S2](comparisons/base-address-test.md) · #12695, #12705, #12713, #12733, #12737 | **Open for the five standard contracts**, standard effects and empty region axiom table. Weakening all four judgments is equivalent to opening an equation of [constant labels](comparisons/base-abstraction.md) or [unused generators](comparisons/base-discard-name.md) at one fresh location. The negative reflection test changes allocation. |
| [Base §1.9](release.md#base-19-record-equations) · #12716, #12731, #12736 | [Loop-free real heap labels](../../../Silmaril/SSA/RecordSaturation/README.md) satisfy both rules. Under the standard table, one entry, one unrestricted exit and four possible witness sorts suffice to test general hiding. A sound [allocator redirection](../../../Silmaril/SSA/BaseInsertion/Signature/RecordTests/README.md) cannot separate the final equations in sequential data contexts. |
| [S2 producer test](comparisons/base-isolated-cell.md) · #12741, #12744, #12746–51 | Remove the caller and frame. From one total nonblocking typing, test the equation at one fresh address. [Staged observations](comparisons/stage-isolated-observations.md) and [ghost key checks](comparisons/ghost-key-transfer.md) settle further cases, even when stronger retyping of the producer is impossible. |
| [§1.9 proof routes](comparisons/revisions-dec16.md#choosing-a-base-proof) · #12740, #12743, #12745, #12752–55 | Returning recursive heap labels satisfy both rules. Other proofs check the intermediate inferences or recover an argument from a witness and temporary cells. The minimal-heap reductions and failure of outcome-only reasoning with choice leave both unrestricted conclusions open. |
| [Later concurrent proofs](comparisons/revisions-dec16.md) · #12756, #12758 | The [port at 9ba67f0](../guides/ssa-krishnaswami-9ba.md) covers the atomic machine, four observations beside changing RA frames, erasure and unit predicates. These source files agree at 97309f8. **T5 singleton proved** for the new determinism predicate. Try the [heap split](comparisons/revisions-dec16.md#split-a-current-history-heap) or [scheduler client](comparisons/revisions-dec16.md#one-outcome-for-a-deterministic-unit). |
| [Sequential H1–H4](comparisons/data-implementation.md) · #12725, #12735 | **Proved with changes of data and logical sorts.** Carry `Der` forward with exact axiom images. Pull back outcomes and equations for sequential code safe in the reduct. [Validate one rewrite](#validate-a-sequential-rewrite-across-signatures) without assuming a source axiom. |
| [Dead store](../guides/ssa-dead-store-premise.md) · #12723 | **Single-value criterion refuted.** Havoc adds no exit at zero. Writing one loses an exit despite the same final heap. The corrected rule tests every value. |
| [Threaded S7 and S11](../guides/ssa-thread-s7.md) · #12689 | **All constructors indexed, directions have different answers.** Detach delay holds with inversion. Fork–join can lose typing in both directions. Inner effect transfer needs an already typed target. The outer whole-lock equation refutes unrestricted transfer of each promise. |
| [Sequential](coverage/sequential.md) · #12696 | Parameter reindexing suffices for the two denotation translations. Unit and abort refute the literal atomic round trip. Recovery up to equations holds. |
| [Heap models](coverage/models.md) · #12697, #12704, #12711 | Fractional inhale can block. One observable return suffices for the integer-loop Π⁰₂ lower bound. Reflection to simple equations fails even in finite proofs. |
| [Powerset S2–S6](../guides/ssa-powerset-structural.md) · #12724, #12728, #12730 | **Finite substitution proved** with the full predicate oracle. Under E1–E5 alone, typing inversion allows a separate existential prefix per disjunct. Requiring one shared prefix fails. [C3](comparisons/powerset-flowcharts.md) fails with varying guards even if every unit action is admitted somewhere (#12722). |
| [Nominal resumptions](../guides/ssa-nominal-resumptions.md) · #12721, #12726, #12729, #12732, #12734 | **Corrected coproduct proved** for a lawful complete Elgot base with final parameter coalgebras. Accessibility or a bounded display suffices. The early operations fail left unit. Individually invariant families obstruct cartesian strength. Without a bound, a neutral part precludes finality. |
| [Parallel and fork](coverage/parallel.md) · #12701, #12710, #12715 | Rebracketing preserves specified observations, including divergence, under the machine hypotheses. Literal associativity fails. Greatest safety with total clauses excludes blocking but permits divergence. Functional ghost observation implements the closed case split. Even in an enclosing program, exhale before divergence preserves closed outcomes under the adequacy premises. An open observer sees the release. |
| [Threaded laws](coverage/laws.md) · #12709, #12720 | Equal arrow grades characterize label meet as a greatest lower bound. Handle uniqueness allows a returned live handle. A refill can block under interference. Cancellation with a finite vector is valid under precision and availability. Measured simulation has a derivation. The one-round square suffices for equality of completed open-pool exits without a variant. It can still lose finite coverage. |
| [Concurrent machine](coverage/concurrency.md) · #12712, #12717 | At empty tokens, open equivalence of embedded trees gives fixed-frame agreement under the stated model laws. Removing the support bound can invalidate witness hiding. D9 needs safety of the right composite. Literal fork–join defeats outer transfer of every effect promise. |
| [Base semantics](coverage/base.md) · #12703 | Precise framed tests correct the informal ghost preconditions. Finite-vector replacement is valid. M12 identifies a unique total local result at one owned input. An unbounded countdown needs more than a natural rank. |

For the printed hypotheses and remaining conclusions see the
[28-note map](release.md#claims-in-the-28-notes) and
[outstanding checks](release.md#outstanding-statement-checks).

### Rule premises and counterexamples

| Claim | Decision and public clients |
| --- | --- |
| Base §1.9 · #12677, #12681, #12686 | [Branch selection, arrow extensionality and reset weakening](release.md#base-19-branch-arrow-and-reset) account for the intermediate terms. For reset weakening, two unit-grade laws suffice (#12694). [Variant simulation](release.md#base-19-simulation-with-a-decreasing-variant) avoids both inlined typings, which can fail simultaneously (#12690). On the standard heap with standard effects and an empty region axiom table, the square provides its own typings. Use `variant_iff` or `variant_ungraded_iff` to check the right endpoint. |
| Base S7 · #12669, #12670, #12676, #12684, #12719 | [One-sided typing](release.md#s7-and-eliminating-a-typing-premise) holds for the five root value contractions and four forward heap representations in the stated tables. [Introducing value binders](comparisons/base-bind-beta.md) works by substitution with a left inverse. [Fix β](comparisons/base-fix-beta.md) can lose all typings in either direction with active read-only invariance. |
| Base S7 · #12727, #12737 | [Fix naturality](comparisons/base-loop-naturality.md) can lose all typings in either direction. [Deleting an unused generator](comparisons/base-discard-name.md) preserves the exact typing. Swapping two generators can lose totality in either direction. Neither result gives parallel equation congruence. |
| Base S7 · #12739, #12741, #12742 | [Embedded value expansion](comparisons/base-value-expansion.md) and [contextual β](comparisons/base-fold-loop.md) work with active invariance. Refined fix β folds without that rule. [Disjoint parallel edits](comparisons/base-change-exits.md) give typing only. |
| Base S7 independence · #12679, #12685, #12687 | **Decided for general contracts.** Both [exchange typings](comparisons/base-s7.md#independence-of-the-two-commute-typings) are independent. For [replacement](comparisons/replace-failure.md), the specification typing is independent. The printed caller premise and producer typing imply the implementation typing. |
| Concurrent L1 · #12672, #12673, #12678, #12683 | [All five primitives](release.md#l1-and-the-two-havoc-rules) satisfy absorption. Exactly free can fail exchange. [Independence](release.md#independence-over-the-smaller-lean-table) tests a smaller signature and does not retract validity. |
| A5 · #12680 | [All three ownership tests](release.md#ownership-tests-in-the-standard-heap) refute nominal process refinement without the relevant owned part. Whole-heap equality can miss this failure. |
| RA locks · #12666, #12671 | [Dynamic standard exits](release.md#lock-claims-in-the-two-schedulers) satisfy supported framed contracts under the safety, initial reservation and current-view hypotheses. The parallel registry with discrete free flags has a different public-name requirement. |
| Heap monad §4.3 · #12688 | [Discard to the separating unit](#discard-in-the-local-heap-monad) is unique for total local computations. Pure discard needs empty footprints. Partiality adds one distinct bottom per footprint. |
| Sequential proofs §9.5 · #12674 | [Kleisli image at the syntactic base](sequential-acceptance.md#which-model-and-which-image) depends on the signature. A pure unit-to-zero signature is inside, a single effectful tick is outside. This says nothing by itself about equality of consequence. |

### Additions to the comparison in #12664

| Claim and public proof | Decision | Boundary |
| --- | --- | --- |
| [Native LetIter · #12662](../../../Silmaril/Calculi/SSABridge/Reflection/README.md) | **Equivalence at the translated signature.** The native abort extension preserves and reflects all intrinsic λ_iter equations for open terms and both endpoint bounds. It also tests λ_lab equality through `D`. | The historical test needs abort sequencing on both sides. The [worked examples](acceptance.md) combine the result with recursive MLIR (#12661) and total heap S8 (#12652). The partial separation (#12659) still applies. |
| [Sail lifetimes · #12663](../../../Silmaril/Machine/MemInterface/V2/Sail/LifetimeOwnership/README.md) | **Proved for finite admissible words.** CSL supplies exclusive byte permissions even across allocation and free. SC, synchronized RA and drained FIFO TSO agree on replies and the final heap. Both race checks pass. | Numeric single-byte tickets, successful fresh allocations and no reuse within the word. Replay gives a pinned path. It does not characterize all source schedules. |
| [Base S2, S7 at an observation · #12665](comparisons/base-coarse-observe.md) | **Directional.** Under functionality and the required resource, eliminating a head observation preserves the exact typing and yields an equation. Insertion can lose every typing even for a unit reply. | In the forwarding example, replacement as a last rule requires all caller environments to have empty name support. A different derivation preserves the equation. This leaves S2 open. |
| [Parallel §§8.1, 9.4(d) · #12666](../../../Silmaril/SSA/RALockRegistry/README.md) | **Obstruction to a proposed extension.** A free lock's view key and guarded domain at exit must be public in the restricted outcome. Registering all legal keys can make the parallel post unsupported, excluding every exit. | The free flags carry the discrete action. The key-indexed family itself can respect permutations. The finite lock context of §8.1 excludes creation and hiding. See [the checklist](release.md#questions-distinct-from-these-obligations) for the later dynamic table. |

### Judgments and observations in the notes

| Claim and public proof | Decision | Boundary |
| --- | --- | --- |
| [Base S2, S7 · #12626](comparisons/base-total-exits.md) | **Proved on embedded λ_lab.** `producer` recovers a stronger fresh exit even when the private name escapes. Contextual stoup β in either direction preserves mode, contract, grade and the equation, even with total loops and active read-only invariance. | The producer certificate uses a total typing at the one-name exit. Ghost terms have [counterexamples](comparisons/base-invariant.md). |
| [Base S2, live names · #12649](comparisons/base-live-names.md) | **Restricted weakening.** At a one-name replacement site, a private name may survive in the result or the heap. For each inhabited input either preserve visible names under substitution or exhibit one unbound exit. Together with producer certificates this covers nested replacements. | Unrestricted weakening in the fixed standard table is open. A failure would need a non-read-only ghost producer with one bound name live on every run at a newly exposed input. Failure to reapply replacement need not preclude another derivation. |
| [Base S2, S7 at a ghost binder · #12660](comparisons/base-inhale-new.md) | **Directional.** From an empty-heap location inhale derive generation at the same mode, exit and grade. The reverse can lose every typing. Recoding the producer can recover replacement equations even with live names. | Given ordinary transport of caller typings, final replacement is possible exactly when the original producer has a stronger total nonblocking typing. `Test.parallel` recovers a comparison by a different proof. |
| [Base S7 at a parallel head · #12635](comparisons/base-par-beta.md) | **Typing holds for embedded rewrites.** Either thread can change by any λ_lab equation. **Congruence fails.** Four typable spellings of one tree have four distinct equation classes. | Standard contracts, empty base table. On inhabited inputs the head forces partial mode and no effect promises. Ghost stoup β can lose all typings in either direction on either side. |
| [Threaded S8 · #12652](../guides/ssa-heap-total.md) | **Proved with one total typing on the standard heap.** Full λ_lab equality, either flag, region or label. Retains the contract and effects. | [Two partial typings fail for the inner flag](../guides/ssa-heap-cycles.md). Even [all eleven exchanges · #12659](../guides/ssa-heap-exchanges.md) fail. At least one of four cancellation laws is necessary. The full partial outer case is open. [Two total typings can fail with other contracts](../guides/ssa-total-exits.md). |
| [Base M8 · #12638](../guides/ssa-finite-exchange.md) | **Restricted validity.** With separate preserved ownership and primitive exchange at every exposed pair, both prefixes total or both finitely branching in every frame suffice. | Mixing the two restrictions fails. Grades alone can hide a ghost action. [Semantic exchange with I9 and nonblocking](comparisons/actions.md) holds. General derivability under I9 fails. |
| [Base §4.9, M9 · #12632](comparisons/resources.md#m9-and-the-rule-for-loops) | **Negative for uniform derivability.** Even the local removal equation, valid in the token model, is underivable with either the bare table or the extra valid round premise. Registering refill derives removal and the loop conclusion. | [#12623](comparisons/reset-separation.md) needs the added premise for the loop separation. Semantic M9 [holds](comparisons/reset-reflection.md) with precision, the round premise and either endpoint typing. |
| [Base M9 at the fixed standard contracts · #12657](comparisons/standard-reset.md) | **Local removal fails in the empty equation table.** A precise predicate on three addresses gives typed endpoints with equal nominal outcomes and no removal derivation. | No total deterministic map can absorb that reset there. The separating observer accepts loop instances with a derivable premise. Admissibility of the loop rule for `Std.specs` remains open. |
| [Historical powerset C1 · #12641](../guides/ssa-powerset-c1.md) | **Reflection fails.** One call with two ghost arguments gives a finite guarded proof at two independently typable endpoints but no finite §4 proof, even pointwise. The equation holds in every §6 implementation. | Also excludes abstract classes with the framed guard law. Intersection of semantic exit guarantees obstructs unconditional completeness even at reflexivity. §7.4 leaves the class unspecified. Optional extensionality changes the rules. |
| [Concurrent L1, §§4.8, 4.11–12 · #12628, #12634, #12643, #12650, #12655](concurrent.md#havoc-in-the-original-concurrent-table) | **Partial derivability.** The table separates exchange from absorption by action, size and equation flag. Use `response_iff` to reduce all frames and typed suffixes to one unframed return. | A single existential formula cover requires a uniform size bound. The family of bounded allocation proofs gives unrestricted semantic pool equality. It supplies no single unrestricted derivation. Free can fail exchange. |
| [Concurrent model §5.8, L3a · #12648](comparisons/nonblocking-paths.md) | **Proved.** Nonblocking tests completion on the same covered finite path, even with repeated observer states. Recording history is allowed in the universal test. | Completion can change the thread run and may diverge. It does not promise a return or extension of every execution. |
| [Single-action nonblocking · #12656](comparisons/nonblocking-paths.md#one-action-and-the-additive-reset) | **Exact frame condition.** For a primitive followed by return, each fitting frame and finite name avoidance set must admit some frame-preserving step. | A reset on additive resources always has a successor but fails this test. Adding the option to stay put passes the test without making the action persistent. |
| [K2 · #12654](../guides/ssa-pool-names.md) | **Nominal agreement. Literal converse false.** The pool avoids unused lock names that the scheduler tree may allocate. The differing exits agree under name restriction. | For one allocating thread, literal equality at all exits holds exactly when the machine state supports the entire lock domain. Two allocations can separate literal exits even from an empty table. |
| [Pool uniformity · #12642](../guides/ssa-local-divergence.md#directly-typed-standard-labels) | **Restricted on the standard heap.** An inner derivation of the projected round square gives full loop equality. A semantic pool square plus finite ghost alternatives in both rounds and the exit gives both directions of `DivAt`. | The latter preserves divergence at the specified observer state. It says nothing about infinitely many marked moves. A typed inhale can have infinitely many alternatives. The [general negative result](corrections.md#pool-uniformity) uses another machine. |
| [P4/T3, uniform representation · #12637](comparisons/contexts.md#uniform-representation-fails-in-the-parametric-calculus) | **False even for closed outcomes.** In a parametric model, one frame and three syntactic substitutions suffice. No single safe non-stopping program with holes preserves even the possibility of a return across all three. | This leaves the standard heap by itself separate. The soundness implication for derivable equations stands. The [P6 converse](concurrent.md#adequacy) has its own refutation. |
| [Parallel §§8.7–8, 9.4 · #12629, #12636](../../../Silmaril/SSA/RALockTranslation/README.md#agreement-for-whole-threads) | **Restricted agreement.** `plain_implies_tracked` transfers an admissible triple forward for all initial known sets. `covered_iff` also reflects it with determinate gives and either no allocation or bounded hidden names at takes. `covered_plan` transports a registered plan. | Postconditions forget the final known set. [Completed handoff](../../../Silmaril/SSA/RALockTranslation/README.md#what-crosses-a-release) transfers the same guarded heap and latest value. It requires the reserved view and a valid split. A triple alone supplies neither delivery nor progress. |
| [All initial known sets · #12647](../../../Silmaril/SSA/RALockTranslation/README.md#allocation-before-acquisition) | **Unconditional transfer fails.** Allocate before taking a one-cell lock. The §8.8 post holds for all initial known sets but fails under §8.7 and local RA, even with a balanced plan. | The loan can contain a pointer to the new private cell. In a named execution an existing history protects its names from later binders. The uninterrupted read result uses that history. |
| [Named critical read · #12651](../../../Silmaril/SSA/RALockTranslation/README.md#exact-outcomes-of-a-named-critical-read) | **Exact exits without interference.** With a free lock, any message at or beyond both input timestamps can supply the reply. Release leaves both views at their join with the message view. | Requires well-formed history and distinct keys. Either current view forces the latest message. `stale_lock` shows why the free bit alone is insufficient. |

### Comparisons of models and languages

| Claim and public proof | Decision | Boundary |
| --- | --- | --- |
| [Freyd categories · #12658](../guides/ssa-freyd-action.md) | **Both presentations over a fixed distributive base.** `roundTrip_eq` recovers the action exactly. `nativeEquivalence` and `comparisonEquiv` identify the native category up to isomorphism respecting its comparisons and pure functor. | `representable_iff` requires central tensor comparisons and preservation of finite coproducts. [Noncentral comparisons can fail](../guides/ssa-freyd-action.md#limits) even for distributive models. This comparison adds no iteration operator. |
| [Model classes · #12633](../guides/ssa-unconditional-consequence.md) | **Premise-free validity differs over Set.** Removing a repeated scan is valid in every strong Elgot monad on Set. An indexed Elgot Freyd model on Set separates the open terms. Their only impure construct is iteration. | Finite input restores this rewrite. On the [ideal background · #12624](../guides/ssa-principal-consequence.md), any unconditional counterexample transfers to a monadic model on the same base and signature. |
| [RA and Dvir–Kammar–Lahav traces · #12631](comparisons/ra-release.md) | **Strict implication.** Exact framed refinement implies concrete and abstract trace inclusion for branching acquire reads followed by a reply-dependent finite list of release writes. Both converses fail, even hiding the final reader. | `one_packing_iff` quantifies over all admissible snapshots and starting views. A single compact clock packing at one state can miss a write. |
| [Alternating reads and writes · #12645](comparisons/ra-sequence.md) | **Exact characterization.** On all compatible finite histories, framed refinement is inclusion of uninterrupted evaluations preserving the complete final memory, view and result. Write-read elimination also holds under interruptions. | Arbitrary packing per snapshot no longer suffices. Pad by the implementation’s write budget. The implication from exact refinement to general interrupted inclusion remains open. |
| [Write-write elimination · #12653](comparisons/ra-overwrite.md) | **Valid in DKL abstract traces with Absorb.** The other nine rules together are insufficient. Concrete trace sets are disjoint. Pinned exact refinement fails even for identical payloads. | With at least one compatible part in the precondition, framed refinement of release lists forces the same ordered writes and result. The abstract law cannot justify deleting a history entry in that model. |
| [Let equations · #12640](../../../Silmaril/Calculi/SSABridge/Dataflow/README.md) | **Preservation and reflection.** One normal form tests λ_iter, λ_lab and the specified native equations for open expressions, two-arm dispatch and seeded feedback. | LetCase covers the open interfaces. LetParIter requires pure operands at every fork for reflection. Effectful sharing matters. `Counter.separation` distinguishes parallel and serial execution. |
| [Nested indexed λSSA · #12644](../guides/indexed-lambda-ssa-nested.md) | **Both directions at every depth.** Binary expansion preserves and reflects possible returns, faults, divergence, exact resumption traces and weak interaction trees. The candidate tests allow independent targets. | Literal inversion on canonical quotations. Arbitrary spellings invert modulo equal expansion. The operational theorems need no typing. Historical equation rules are a different test. |
| [Capturing MLIR · #12639](../guides/mlir-ssa-ordered-captures.md) | **Proved for typed `SCF.IfWhile.Program`.** Pass captures explicitly. Compare the full ordered observations of the resulting λ_iter term. | This grammar fixes where captures can occur. [Arbitrarily nested grouped loops](../guides/mlir-ssa-ordered-traces.md) use explicit inputs. Neither grammar includes arbitrary dialect invocation. |
| [Recursive MLIR captures · #12661](../guides/mlir-ssa-recursive-captures.md) | **Both directions at arbitrary depth.** Close the recursive SCF blocks or quote them as isolated indexed MLIR terms. Test ordered observations of the lowered λ_iter program, including silent and productive infinite runs. | The quote/decode inverse uses the generated signature. `Indexed.satisfaction` and `presented_iff` compare observation sets in the packed model. A capture error can preserve the final result while changing the calls. |
| [Sail and source CSL · #12630](../../../Silmaril/Machine/MemInterface/V2/Sail/RangeOwnership/README.md) | **Proved for split ranges.** An unlocked two-byte program has both source typings, exclusive claims and race freedom under both policies. Either write order reaches ordered readback after join when the addresses fit. | The source proof generates permissions for a certified fragment. A general mixed request handler need not have this certificate. |
| [Scheduled copy · #12646](../../../Silmaril/Machine/MemInterface/V2/Sail/RangeOwnership/Copy/README.md) | **Proved for any unrolled length.** A child copies the bound replies from a source range while its parent writes a separate byte. Every completed raw run preserves the frame and has the specified final bytes. | Exact encoding, visible owned bytes, disjoint ranges and an admissible start. `runs` constructs a witness at positive length with fitting addresses and a fresh child ID. |
| [Sail mixed accesses · #12627](../../../Silmaril/Machine/MemInterface/V2/Sail/FutexDRF/Limits/README.md) | **Negative outside the protection premises.** Aliasing a lock word can separate weak and SC results. An initially absent byte needs an earlier plain store before a successful access. | Actual prefixes can agree while an infeasible success offer causes full conflict UB. Raw handler errors, issue-time faults and failed comparisons have different tests. |

## Validate a sequential rewrite across signatures

Suppose a library call and its replacement have an exact equation
proof after translation. To use it in the source model, supply the
target model laws, the source machine's identification with the reduct
and fault freedom of both source terms on every admitted framed input.
[The validation corollaries](../../../Silmaril/SSA/DataImplementation/Validation/Thms.lean)
give semantic equality with both partial typings. They leave source
derivability and totality separate.

In this [heap example](comparisons/data-implementation.md#clients)
a data sort and a logical sort both map to optional heap values.
The call returns its argument. The target proof uses two β rules.
The client never assumes the echo law in the source theory.
Save it as `Validate.lean`.

```lean
module
import Silmaril.SSA.DataImplementation.Validation.Thms
import Silmaril.SSA.DataImplementation.HeapExample.Thms

open SSA SSA.Ref SSA.Ref.DataImplementation HeapExample

-- Check the target contracts. Its region axiom table is empty.
private theorem checked : ImplementationMaps.ValidModel (Std.specs ℕ) :=
  ⟨Std.equivariant, Std.noInvent, Heap.w1, Std.w2, Std.specs_valid, fun _ _ _ _ h => h.elim⟩

private theorem safe_return : SafeReg returning .emp := by
  intro γ _ _ _ _ _
  simp only [returning, RTm.den]
  exact Machine.not_faults_ret (M := model.M)

-- Both programs are sequential. The installed call is safe even in a frame.
example : EqReg (.arr data .emp Fx.one) calling returning .emp :=
  values.validate_region calls rfl checked trivial trivial (safe_calling _) safe_return equation_image

-- Use the same target proof under a binder.
example : EqLab (.arr data .emp Fx.one) calling.lam returning.lam (.arr data .emp Fx.one) :=
  values.validate_label calls rfl checked trivial trivial
    (fun γ x => safe_calling .emp (γ, x)) (fun γ x => safe_return (γ, x)) (.congLam equation_image)

#print axioms Values.validate_region
#print axioms Values.validate_label
```

```sh
lake build --wfail +Silmaril.SSA.DataImplementation.Validation.Thms +Silmaril.SSA.DataImplementation.HeapExample.Thms
lake env lean -DwarningAsError=true Validate.lean
```

## Discard in the local heap monad

The last remark of `heap-monad.md` §4.3 concerns arrows **to the
separating unit**. In the pure slice, arrows preserve footprints and
the unit has empty footprint. The total local monad can relinquish
the owned cells. [`totalUnitIso`](../../../Silmaril/SSA/HeapDiscard/Thms.lean)
identifies its computation object at the unit with the terminal family.
In the partial monad (§4.5) each footprint permits either relinquishing
the cells or bottom. An inhabitant of the source family witnesses that
the two arrows below differ.

```lean
module
import Silmaril.SSA.HeapDiscard.Thms

open Silmaril.SSA Silmaril.SSA.HeapSlice Silmaril.SSA.HeapLocal

example (X : HeapSlice.Obj ℕ) (x : X) (hx : X.fp x ≠ SSA.SepAlg.emp) :
    ¬ Nonempty (Hom X (HeapSlice.unit ℕ (SSA.Heap ℕ))) :=
  fun h => hx ((pure_discard_iff X).mp h x)

example (X : HeapSlice.Obj ℕ) (f : Hom X (T false (HeapSlice.unit ℕ (SSA.Heap ℕ)))) :
    f = discard false X := eq_discard f

example (X : HeapSlice.Obj ℕ) (x : X) :
    discard true X ≠ undefinedDiscard X := partial_discard_ne X x
```

## EEC† duality and purity

Krishnaswami's [purity remark](../../../Silmaril/SSA/Krishnaswami/EEC/DualEqv/Defs.lean)
concerns the test on **syntax**. `Cmp.isPure_dc` preserves the test.
Here is the missing reverse-direction counterexample as a
[public theorem](../../../Silmaril/SSA/CalculiTranslations/Purity.lean).
Apply a linear identity to an abort. Linear application fails the test.
Dualizing substitutes into the abort, which drops the application.
The value context contains the empty type. This gives no separating
runtime input and leaves [equational involution](comparisons/translations.md)
intact.

```lean
module
import Silmaril.SSA.CalculiTranslations.Thms

open SSA.EEC

example (S : SSA.Sig) (P : CTy S.Base) :
    ∃ t : Cmp S [.zero] (some P) P, t.isPure = false ∧ t.dc.isPure = true :=
  SSA.CalculiTranslations.dual_does_not_reflect_purity S P
```

## Check the public imports

Each row of [current-api.tsv](current-api.tsv) gives a test or a merged
proof PR number, the **one** import to use, a namespace and names relative
to it. For the numbered rows the two jobs `CI` and `lean / check on prove`
succeeded on the corresponding PR head. The earlier
[fixed revisions and kernel replay](checks.md) are separate.
In particular [#12595](https://github.com/hiloopai/silmaril-lean/pull/12595)
has a [later check on 17 unchanged files](https://github.com/hiloopai/silmaril-lean/actions/runs/49723108562/job/153171224249).
It has no successful ready-state proof job of its own.
The `embedded-fix` row is also unnumbered.
[#12742](https://github.com/hiloopai/silmaril-lean/pull/12742) skipped Lean on the PR.
The identical squash tree passed [Lean](https://github.com/hiloopai/silmaril-lean/actions/runs/49774917791/job/153343124307)
and [CI](https://github.com/hiloopai/silmaril-lean/actions/runs/49774917791/job/153347896004) after merge.

Run the [status checker](../../../tests/ssa/krishnaswami/check_current.py)
from the repository root with Python 3 and the pinned Lean toolchain.

```sh
lake env python3 tests/ssa/krishnaswami/check_current.py
```

Expect **1037 names, 206 individual imports, 75 worked examples**. Set `JOBS` to run
several Lean processes concurrently. The example count is for this
revision. If a linked page gains clients, the checker also runs those.
The checks run in three stages.

1. Verifies the notice, index digests, source paths represented by
   public headers, the 28 keys in the release guide and the 1,009
   contiguous source intervals. No source checkout is required.
2. Builds the selected imports, example dependencies and original
   umbrella with warnings fatal. This includes SQLite and machine
   libraries. It checks the [217 selected pinned names](declarations.tsv)
   through the umbrella and each current list with **only its own
   import**. Separate Lean processes prevent one import masking another.
3. Runs the standalone examples listed in the script with their
   own imports. It checks transitive axioms of the selected names,
   the named theorems in [clients](clients.md) and [acceptance](acceptance.md)
   and all explicit `#print axioms` queries. Only `propext`,
   `Classical.choice` and `Quot.sound` are permitted.

To check only the source inventory, run
`python3 tests/ssa/krishnaswami/check_current.py --indices`.
If you have a local source repository, add `--source PATH` to
verify the pinned Lean tree, the 545 tracked paths and the length
of every note directly from the Git objects. This reads the pinned
commit regardless of the checked-out branch.

The separate [pinned axiom audit](../../../tests/ssa/krishnaswami/Audit.lean)
checks the whole original port, including private proofs. After building
the umbrella, run

```sh
lake env lean -DwarningAsError=true tests/ssa/krishnaswami/Audit.lean
```

For **fresh kernel replay** of the two validation corollaries and their
dependencies, run the following. It is a separate check from seeing
the public names, compiling the examples or inspecting their axioms.

```sh
m=Silmaril.SSA.DataImplementation.Validation.Thms
lake build --wfail +$m
make check CHECK_TARGETS=+$m
lake env leanchecker --fresh $m
```

For the [new record corollaries](release.md#from-weakening-to-record-equations)
use the same commands with `m=Silmaril.SSA.BaseRuleRepair.Protected.Thms`.
For concurrent T5 use `m=Silmaril.SSA.EffectResults.Unit.Thms`.
The earlier record certificate uses `m=Silmaril.SSA.BaseRuleRepair.Footprints.Thms`.
[Previous replay commands](https://github.com/hiloopai/silmaril-lean/blob/bb55b36f3311cd5135f8f317391a08d2fff109e9/docs/projects/compilers/ssa-v2/current.md#check-the-public-imports)
cover purity, recursive MLIR, havoc and the variant test. For the
recursive capture example with `#guard` in a `module` file, also
add `meta import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Chunks.Thms`
so elaboration can evaluate the trace lists.

### Maintaining this guide

After a batch of proofs merges, pick a public main commit. Compare
quantifiers, judgments and observations with the cited note. Add the
decision here and a single-import row, then revise the
[release checklist](release.md#release-checklist) and run the examples.
Date the comparison separately from any larger kernel replay. A missing
premise or counterexample changes the decision even if the import still
works. Keep the three source indices and the notice fixed.
