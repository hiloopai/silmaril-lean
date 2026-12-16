# Neel Krishnaswami’s SSA calculi

**Neel Krishnaswami** wrote *ssa-v2*, including its Lean development,
proofs and accompanying notes. Silmaril publishes the adaptation with his
permission. See the [notice](../../../../NOTICES/KrishnaswamiSSA/README.md)
and [scholarly sources](papers.md). In particular, *The Denotational
Semantics of SSA* is joint work by **Jad Ghalayini and Neel Krishnaswami**.
The comparisons with existing Silmaril languages, new models and additional
proofs are attributed separately below.

The reference revision is `80df7eaef18731316a51ccf036a32b6eb662b033`
on the history of `master`. This guide answers three questions independently.

1. Where is the result stated in the notes?
2. What does the pinned Lean development actually prove?
3. Where can a Silmaril user import the result, and what remains to be proved?

At the [audited Silmaril revision](checks.md#silmaril-results)
all **495 pinned Lean topics** are available through
[`Silmaril.SSA.Krishnaswami.Thms`](../../ssa-krishnaswami.md).
The notes contain further arguments, alternative models and open
questions. The checklists track this larger scope. Additional imports
give [Krishnaswami’s later proofs](../../ssa-krishnaswami-extensions.md)
on the original judgments and [new Silmaril results](checks.md#additional-results).

## Find a result

Start with [three runnable clients](clients.md) to generate typed terms,
validate a native translation, use either separation logic API, or
connect a guarded allocation to a futex word.

| To look up | Start here |
| --- | --- |
| File, dependency, section or theorem number | [All 545 source paths](files.tsv) · [all 28 notes by line range](sections.tsv) · [selected declarations by topic](declarations.tsv) |
| A result outside the pinned import | [Selected declarations by claim and public import](extensions.tsv) · [verification](checks.md#additional-results) |
| λ_iter, λ_lab, EEC†, categories, models, duality, completeness, lexical and ordinary SSA | [Sequential calculi](sequential.md) |
| Nominal state, computation trees, ghost operations, assertion theories, theory morphisms, two threads, release/acquire (RA) | [Assertions and parallel execution](assertions.md) |
| The current fork/join calculus, scheduler, separation logic, segments, pool observations, laws, adequacy and fairness | [Concurrent λ_lab](concurrent.md) |
| Native LetSeq, LetCase, LetIter, LetPar, LetParCase, LetParIter, LambdaSSA, memory models, race UB and the SQLite dialect | [Silmaril interfaces and outstanding comparisons](integration.md) |
| Which results changed, had counterexamples or gained hypotheses? | [Corrections](corrections.md) |
| Which source and target checks have been run? | [Build, proof audit and update procedure](checks.md) |

The source module `SSA.G.N` has path `lean/SSA/G/N.lean`. Its
public Silmaril import is `Silmaril.SSA.Krishnaswami.G.N.Thms`.
The declaration namespace stays `SSA`. For example, import
[`Silmaril.SSA.Krishnaswami.Iter.Syntax.Thms`](../../../../Silmaril/SSA/Krishnaswami/Iter/Syntax/Thms.lean)
to use `SSA.Tm.up_pure`. [Named term syntax](../ssa-label-syntax.md) is
a Silmaril addition. For SSA blocks use
[region syntax](../ssa-region-syntax.md). See [the header inventory](checks.md#checking-a-silmaril-checkout)
for a way to resolve paths against any checkout, including earlier revisions.

## Comparisons by topic

Each guide identifies the exact fragment, observations, assumptions
and public imports for its comparison. See the
[remaining questions](#outstanding-comparisons) before generalizing
from a checked example.

| Pinned topic | Detailed comparisons |
| --- | --- |
| Categories, models and syntax | [Foundations](comparisons/foundations.md) · [translations](comparisons/translations.md) |
| SSA and control flow | [Lexical rules](comparisons/lexical.md) · [ordinary blocks](comparisons/ordinary.md) · [finite arities and MLIR](integration.md#finite-arities-and-mlir-regions) |
| Assertions and one thread | [Transformers and powersets](comparisons/transformers.md) · [owned resources](comparisons/resources.md) · [reset simulation](comparisons/reset-simulation.md) · [reset reflection](comparisons/reset-reflection.md) · [executions](comparisons/actions.md) · [implementation maps](comparisons/implementations.md) |
| Two threads and shared memory | [Parallel execution](comparisons/parallel.md) · [release and acquire](comparisons/ra.md) · [later history compression](comparisons/ra-f.md) |
| Dynamic threads | [Base and threaded rules](comparisons/rules.md) · [weakening](comparisons/base-preservation.md) · [contextual β](comparisons/base-contextual-beta.md) · [safety, segments and pools](comparisons/traces.md) · [equations, contexts and fairness](comparisons/contexts.md) |

## Reading the checklists

A checked box records evidence for the **specified claim and premises**.
It can record a refutation. An unchecked box asks for work at the
audited snapshot. Read the labels as follows.

| Work remaining | What would settle it? |
| --- | --- |
| **Comparison** (default for an unmarked box) | Compare the stated rule, hypotheses, or construction with the public API. The existence of a declaration alone leaves this step open. The comparison may extend beyond its statement. |
| **Obligation** | Formalize a specific assertion, complete a case of an argument or discharge a model hypothesis. If it fails, exhibit a counterexample and state the repaired result. |
| **Conjecture** | Prove or refute the indicated mathematical proposition, keeping its quantifiers and observations fixed. |
| **Research** | Choose a new syntax, model, observation or generalization. Alternative designs can be incompatible. |

**Hand** and **Sketch** describe the form of the original argument.
**Open** marks an unresolved question. **Negative** means the
object of comparison is a failure or limitation. **Gap** identifies
what a nearby result leaves out. Source numbers are local to the
note and model. In particular, (S7) and (T2) have different scopes
in the base and concurrent calculi. Use the
[stoup substitution example](checks.md#testing-both-sides-of-stoup-substitution)
to see how to test a failure and a restricted theorem together.

In `sections.tsv`, `note` abbreviates `notes/<note>.md`.
The 1,009 inclusive, one-based intervals partition the 29,356 lines.
A heading starts a range which ends before the next heading or indexed
item. Adjacent ranges can belong to the same argument. `work` selects
the main checklist heading. `Notes` also covers link definitions.
`declarations.tsv` expands short checklist names to their fully qualified
names and defining source topics. The index includes definitions,
constructors and assumptions as well as theorems. Read a conditional
theorem together with the obligations on its parameters.

## Dependency order

`files.tsv` includes 495 Lean topics and the `SSA` import root,
28 Markdown notes, 14 PDFs and seven build or documentation support
files. `imports` lists direct **source-local** edges as `G.N`.
`@direct` denotes the rows marked `direct`. `depth` is zero for a
topic without local imports and otherwise one plus the maximum depth
of its imports. Use the file order induced by depth within and across
groups. The graph of files is acyclic even though the larger groups
depend on one another.

| Work | Source groups and key dependencies |
| --- | --- |
| Syntax, models and sequential metatheory | `Iter`, `Lab`, `EEC`, `Cat`, then `Trans`, `Complete` and the categorical and relational parts of `Model`. The three syntaxes can be used without completeness. |
| SSA presentations | `Lex` uses labels, translations and completeness. `Ord` connects blocks and dominance to the lexical presentation. |
| Execution and assertions | `Nom` and `Dom`, then `Tree`, `Run`, `Ghost`, the heap and RA parts of `Model`, `Par` and `Ref`. Check the early dependencies on `Model` and `Thread` before dividing this work. |
| Threads and concurrent theory | `Seg`, `Thread`, `Conc` and `Std` interleave. Separate machine safety, equality beside an environment, adequacy, and discharge of the laws by a specific model. |

The root imports 421 topics directly and another 70 transitively.
**Four lie outside its closure**. Importing `SSA.Std.MetaRewrite`
also reaches `SSA.Conc.TermSim`, `SSA.Conc.MetaRewrite` and
`SSA.Conc.MetaEtaVal`. These include product η, rewriting of typing
and precision of newly created locks. Include all four in a release.

## Results beyond the pin

[The index](extensions.tsv) records the public import, exact name
and replay revision for each selected result. See the
[build and replay batches](checks.md#additional-results) for the
review at [`85f8ee1`](https://github.com/hiloopai/silmaril-lean/commit/85f8ee1ee8dac14d677514b908480aaeb21eeccb)
and the separately checked additions at
[`f305511`](https://github.com/hiloopai/silmaril-lean/commit/f305511e4870f721cdef301df85d2f4093376bba),
[`75f1bf1`](https://github.com/hiloopai/silmaril-lean/commit/75f1bf101953f45ca48c0a5700bc0108986a0070)
and [`d490c20`](https://github.com/hiloopai/silmaril-lean/commit/d490c2024973cc59f4a0d483b8f3f92fe7385cf0).

The comparison of 16 December 2026 uses [`654d69e`](https://github.com/hiloopai/silmaril-lean/commit/654d69ec2182eaddc8021c1593cd33d2847fe366)
for the two later calculi and the expanded comparisons. An
amendment at [`07f231d`](https://github.com/hiloopai/silmaril-lean/commit/07f231d054939f326e6fb13b756ca89370a31833)
covers total threaded S8, bracketed RA locks, expression tests
and derived receiver laws. At [`fbf1808`](https://github.com/hiloopai/silmaril-lean/commit/fbf18084172a6ad8a9012aed3a30f98d1f733cc9),
**1,791 selected names resolve through 751 individual public imports**.
The [checklists](#reading-the-checklists) cover questions beyond
these selections. “Open” below is relative to this revision.

- [Pool equivalence and refinement](concurrent.md#pools) (P7–P8)
  cover **unbounded** typed thread trees. The [interpretation of resumptions](concurrent.md#segments)
  distinguishes safe representatives from arbitrary supported trees.
  [Typed contexts](concurrent.md#adequacy) admit a common program
  on token-independent fillings. Inner equations give equal
  scheduler outcomes in these contexts, including divergence.
  The converse of (P6) fails even for the original inductive
  contexts. Open ends reveal a lock formula erased by the scheduler.
- [Krishnaswami’s later proofs](concurrent.md#thread-laws) give eight
  more thread laws, a converse for embedded trees and uniformity
  for typed thread equality. The adaptations preserve the pinned
  safety rules. There is also a [revised safety and subtyping
  interface](../../ssa-krishnaswami-revised.md). A new counterexample
  rules out the original unrestricted `forkJoin` field.
  Silmaril proves the four fork equations on typed inputs.
  [Standard soundness](concurrent.md#adequacy) covers **every**
  pinned concurrent derivation, including the 15 typed laws.
  Pool equality alone cannot preserve all three effect predicates.
  [Unrestricted pool uniformity](corrections.md#pool-uniformity)
  fails even for local actions and valid closed labels.
  The separating run needs infinitely many environment moves.
- The [heap slice](assertions.md#heaps) supports commutative strong
  monads in both total and partial modes. Both are finitary.
  Their algebra categories are locally finitely presentable
  and symmetric monoidal closed. Partial heaps interpret both
  feedback operators. [Local outcomes and
  independence](assertions.md#executions) (M12, M8) hold under
  the additional locality hypothesis on specified actions.
  Primitive exchange alone fails to imply either result.
  Even with (I9), [two typed nonblocking prefixes](checks.md#testing-exchange)
  refute general derivability of (M8) in the pinned calculus.
- [Fair scheduling](concurrent.md#fairness) preserves finite exits
  and faults. Divergence can arise inside one turn or along a
  fair infinite path. Thread fairness alone cannot rule out
  repeatedly reading a stale message.
- [Moving frames](assertions.md#parallel) distinguish full
  two-way agreement from agreement under nominally controlled
  environments. Unrestricted (A3) fails for sequencing and
  iteration on infinite marked interactions. For
  [raw RA memory](assertions.md#ra), all six heap laws fail
  together at one current part under exact observations.
  [Erased action-tree outcomes](corrections.md#history-frames-and-erased-results-at-b387723)
  in the later machine satisfy the six restricted laws.
- [Certified RA pools](assertions.md#ra) agree with the standard
  scheduler on exits, faults and divergence. Replacing the abstract
  locks with private CAS words preserves exits and faults. Repeated
  failed probes can introduce divergence.
- [Local spawning regions](assertions.md#parallel) now have a
  sequential image after closing, even when a loop spawns children.
  [Historical assertion models](assertions.md#transformers)
  distinguish validity on the precondition from validity under
  all frames. See the [flowchart results](assertions.md#morphisms)
  for the proofs of all-partial (C3) under identity effect laws
  and the refutations for other classes of interpretations.
- [Native equations](integration.md#let-family) separate historical
  LetIter and LambdaSSA rules from inherited λ_lab equality.
  [Two-sided lifting](checks.md#testing-two-sided-lifting) can
  fail in the pinned threaded calculus. [One read](../ssa-total-exits.md)
  suffices with a valid imprecise specification, two **total**
  typings at the same grade and identical trees.
  For **sequential** standard heap rules, one partial typing
  suffices even at restrictive exits, with allocation and
  pure uniformity. The [threaded result](concurrent.md#judgements)
  reduces full lifting to a loop rule and proves a measured
  case of pure uniformity.
- [Lexical SSA](sequential.md#lexical) has exactly the inherited
  λ_lab equations on paper regions. Standalone expressions
  also have exactly the inherited λ_iter equations.
  Paper syntax excludes expression loops and permits arbitrary
  recursive blocks.
  [Flat graph padding](integration.md#finite-arities-and-mlir-regions)
  preserves infinite paths, invocation histories and divergence.
- [Implementation maps](assertions.md#morphisms) transport
  entire threaded derivations under checked generator premises
  with a fixed scheduler. This gives no cross-runtime pool
  equality. A lossy reset breaks congruence in the base
  system. A typed left inverse suffices.
- [Heap completeness](assertions.md#morphisms). Unrestricted
  C2 is false even for one allocation. Two derivable
  endpoint typings give a distinct conjecture, equivalent
  to comparing direct blocks with the universal post and
  at most one admitted heap per environment.
  One-name and vector results have different rule tables. For loop-free
  reads, writes and frees the [later theorem](../../../../Silmaril/SSA/TypedCompleteness/Existing/README.md)
  needs no typing premise or bound on input size.
  [C4](../ssa-morphism-oracle.md) holds at derivably typed
  endpoints with a full outcome oracle. Adding region
  extensionality throughout a proof still fails to give
  unrestricted completeness.
- [Typed closure conversion](../ssa-closure.md) checks captures
  at creation and compiles indirect calls to ordinary SSA.
  [Ordered MLIR](../mlir-ssa-ordered-effects.md) compares
  state and explicit fault exits of acyclic code, including
  switches whose arms return no values. [Feedback](../mlir-ssa-ordered-loops.md)
  covers finite outcomes and productive restarts.
- [Sail replay](integration.md#memory-and-races) covers
  coherent streams under the link conditions. The protected
  `prog2` has no infinite stream. Two recursive writers
  admit one, while all their offers remain race-free.

## Outstanding comparisons

At `fbf1808` the pinned Lean modules, the worked models and
the [language clients](clients.md) are available. A full account of
the notes also needs the cases below. In particular, read
[the later results](#results-published-after-the-replay) on S7,
typed C2, categorical consequence and RA. The linked checklists distinguish
the rule table, hypotheses and observations for each test.

### Proofs and conjectures in the notes

| Question | What is left to settle |
| --- | --- |
| [S2 and S7](assertions.md#refinement) | For substitution at exact contracts, test a producer needing both active read-only invariance and effect transfer. For β, test total stoup expansion of embedded λ_lab with that invariance and rewriting inside parallel threads. [Threaded preservation](concurrent.md#judgements) also needs tests by schema and direction. Unrestricted preservation already has counterexamples. |
| [Threaded S8](../ssa-uniform-exits.md) | At the standard heap, decide the unmeasured loop rule of `heap_iff`. A basic square and a decreasing variant suffice. The two-total-typing refutation uses another valid specification. |
| [M8](assertions.md#executions), [M9](assertions.md#ghosts) and [L1](concurrent.md#laws) | Test I3 exchange with total or finitely branching prefixes. For base M9 derive removal absorbing a precise reset without new schemas, or find another syntactic proof or separation. Semantic M9 is proved with either endpoint typing. For threaded L1 decide guarded action/havoc derivability **with the pinned table**. |
| [Nominal C1–C3](assertions.md#morphisms) | Test standard typicality with the full fixed data laws. Decide typed C2 for exact inputs with multiple allocations mixed with other operations. For C3 test arbitrary nested silent control with no promising grade. The validity-to-derivability claims for untyped C1 and C2 have counterexamples. |
| [Historical powerset C1](assertions.md#transformers) | Compare the original §4 rules with the guarded presentation. Completeness with arbitrary semantic covers need not yield a finitary proof system. |
| [Pool uniformity](corrections.md#pool-uniformity) and [context holes](concurrent.md#adequacy) | Decide forward divergence at a specified position with infinitely many nominal successor classes under locality. The full order already fails on infinite marked interaction. Test representation of arbitrary fillings up to observation. Literal representation fails. |
| [Two-thread RA](assertions.md#ra) | Extend compositional lock translation beyond bracketed sections. Test nested acquisition, unbalanced transfer and posts about retained knowledge. Free with a retired zero history has a framed partial triple. It can prevent address reuse. |

### Limits of translation validation

These comparisons concern Silmaril integrations. State a stronger goal
explicitly before using the corresponding client for a release claim.

| Goal | Test still needed |
| --- | --- |
| [All categorical and monadic interpretations](integration.md#which-models-does-a-comparison-quantify-over) | The [later separation](#results-published-after-the-replay) refutes agreement over Set for arbitrary premises. Test finite premises and premise-free validity separately for effectful equations. |
| [Native Let family and LambdaSSA](integration.md#equational-theories) | Compare the exact extended relations through the whole translation and its inverse on the admitted image. Test interfering parallel computations separately. Historical relations already differ. Ordered expansion and preservation of successful returns do not imply arbitrary equational reflection. |
| [Finite arities and MLIR](integration.md#finite-arities-and-mlir-regions) | Check faults and blocked requests under flat CFG padding, and pointwise runs after packing. Feedback validation covers finite explicit fault exits and productive restarts. An independent target can have additional divergence. |
| [Sail](integration.md#memory-and-races) | Generate supported requests, permissions and progress from source code beyond the protected graph. Coherent streams, a race-free typed example and isolated handler endpoints leave allocation, waits, lifetimes, interfering calls and observations after a reachable race to check in combination. |
| [SQLite](integration.md#sqlite-shared-library) | The dialect and selected symbols have proofs. Whole-library validation needs a symbol inventory tied to one image, fetched bodies, ABI and memory evidence, foreign call contracts and paths through errors, callbacks and synchronization. Instruction coverage alone does not meet this test. |

### Research directions

- Choose stronger observations for [escaping children](assertions.md#parallel),
  [open deadlocks and private spins](concurrent.md#fairness). An order
  exposing new behavior needs new proofs of congruence and adequacy.
- Test [RA refinement](assertions.md#ra) in contexts sharing histories and compare with
  Dvir, Kammar and Lahav. Their model is discussed as background.
  Keep the [later history machine](corrections.md#history-frames-and-erased-results-at-b387723)
  separate, particularly full program-level RA-F and environments
  observing raw history data.
- Investigate [semantic purity and higher-order models](sequential.md),
  [linear resources and alternative assertion languages](assertions.md#transformers)
  and [changing the sorts or scheduler](assertions.md#morphisms).
  These extend the specified languages or model classes.

### Results published after the replay

At [`689ff41`](https://github.com/hiloopai/silmaril-lean/commit/689ff412069031d7b823d786fa40dd14c2949f1d) the following public comparisons
narrow the questions above. [Individual imports and checks](checks.md#additional-clients-outside-the-replay-batches)
are available. These results are outside the replay and
single-import totals for [`fbf1808`](https://github.com/hiloopai/silmaril-lean/commit/fbf18084172a6ad8a9012aed3a30f98d1f733cc9).

- [Same-base consequence](https://github.com/hiloopai/silmaril-lean/blob/689ff412069031d7b823d786fa40dd14c2949f1d/docs/projects/compilers/ssa-same-base-consequence.md). With one sort, two pure
  instructions and one effectful instruction,
  `Orbit.separation` gives countably many closed λ_iter
  equations entailing a closed loop equation in all strong
  Elgot monads on Set. An indexed Elgot Freyd model over
  the same Set satisfies every premise and falsifies the
  conclusion. `monadic_subset_iff` shows that every proper
  subset loses the implication. The separation transfers
  to λ_lab and lexical and ordinary SSA. Consequence for
  pure value equality agrees on every base.
- [Stoup expansion with an active invariant](https://github.com/hiloopai/silmaril-lean/blob/689ff412069031d7b823d786fa40dd14c2949f1d/docs/projects/compilers/ssa-v2/comparisons/base-invariant.md).
  `no_region` and `no_label` exclude even partial typing after
  expansion. The original proof needs read-only invariance.
  It uses ghosts. The embedded case remains separate.
- [Typed heap completeness](https://github.com/hiloopai/silmaril-lean/blob/689ff412069031d7b823d786fa40dd14c2949f1d/Silmaril/SSA/TypedCompleteness/Reserve/README.md).
  `Reserve.normalize` moves a bounded number of fresh
  allocations before a mixed block at exact inputs, with
  a derivation in the original calculus. It remains to
  align hidden names between two such programs.
- [Fixed-frame maximality](https://github.com/hiloopai/silmaril-lean/blob/689ff412069031d7b823d786fa40dd14c2949f1d/docs/projects/compilers/ssa-v2/comparisons/ra-order.md).
  `RAOrder.greatest` characterizes the greatest frame-stable
  order preserving supported partial and total contracts.
  Parallel composition uses separate safe parts.
  `shared_history` refutes replacement beside an interfering
  writer even with two-way moving-frame agreement.
- [Guarded read](https://github.com/hiloopai/silmaril-lean/blob/689ff412069031d7b823d786fa40dd14c2949f1d/Silmaril/SSA/RALockTranslation/README.md#recovering-heap-triples-for-guarded-reads).
  `guarded_read_all` recovers the source bracketed read
  contract by testing all RA view keys. One fixed pair
  can exclude a compatible input.
- [Raw publication](https://github.com/hiloopai/silmaril-lean/blob/689ff412069031d7b823d786fa40dd14c2949f1d/Silmaril/SSA/RAVPool/README.md#why-erase-the-final-lock-view).
  `raw_publication_distinguishes` gives two related trees
  with identical public ends. Acquiring then releasing
  raises the final lock view from 0 to 1 at one name.
  Immediate return preserves 0. No environment move is needed.

See the [previous addendum](https://github.com/hiloopai/silmaril-lean/blob/d726f61aa1a9a4e4c54372a43261e5ed9ddf2020/docs/projects/compilers/ssa-v2/README.md#results-published-after-the-replay)
for the comparison at `07f231d`.

## Later revisions

[The comparison](corrections.md#after-the-pin) records later work by
Krishnaswami on effects, lock precision and thread laws. See the
[changed paths through dc29232](delta.tsv) and
[further changes through 6f25f34](delta-later.tsv).
The [changes through 2a270df](delta-typing.tsv) include
[decisions 41–43](corrections.md#preconditions-and-typing) on
preconditions, unreachable exits and facts passed to fork children, the
[restricted fork–join proof](corrections.md#restricted-fork-and-join)
and the
[proposed ghost calculus](corrections.md#proposed-ghost-calculus).
The [changes through 98dd29c](delta-uniformity.tsv) cover
[pool uniformity](corrections.md#pool-uniformity) and
[decision 44](corrections.md#decision-44), which defers
relational reasoning and keeps observation and choice.
The [statement comparison through 28edfc9](delta-fork.tsv) includes
[the new fork rules and decision 45](corrections.md#fork-preconditions-and-choice).
See [decision 46 and the repaired aggregate](corrections.md#decision-46)
for the seven modifications through `dd05345` and
[precondition rewriting](corrections.md#rewriting-under-the-precondition)
for the next eleven paths through `eedafd0`.
The [16 December 2026 comparison](corrections.md#source-changes-of-16-december-2026)
identifies later changes to concurrency and the separate RA history
model. The [public version at `418a92e`](../../ssa-krishnaswami-dec16.md)
covers all 576 topics, including the one omitted from its source root.
[The extension at `b387723`](corrections.md#fork-motion-and-contextual-equality-at-b387723)
proves all 15 laws in the changed thread and lock calculus.
Use [the 583-topic version](corrections.md#history-frames-and-erased-results-at-b387723)
for exact history frames and erased owned outcomes.
The three indices `files.tsv`, `sections.tsv` and `declarations.tsv`
stay tied to the reference revision.
