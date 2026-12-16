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
| Assertions and one thread | [Transformers and powersets](comparisons/transformers.md) · [owned resources](comparisons/resources.md) · [reset simulation](comparisons/reset-simulation.md) · [executions](comparisons/actions.md) · [implementation maps](comparisons/implementations.md) |
| Two threads and shared memory | [Parallel execution](comparisons/parallel.md) · [release and acquire](comparisons/ra.md) |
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
and derived receiver laws. At the latter revision, **1,676
selected names resolve through 700 individual public imports**.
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
  omits pure uniformity.
- [Lexical SSA](sequential.md#lexical) has exactly the inherited
  λ_lab equations on paper regions. The restriction excludes
  expression loops and permits arbitrary recursive blocks.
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
  to one identity-effect exit with the universal post.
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
  switches whose arms return no values.

## Outstanding comparisons

The following tests would change a coverage judgment at
`07f231d`. For C1–C3, S7, RA and divergence, also consult the
[results published after the replay](#results-published-after-the-replay).

| Kind | Question and required evidence |
| --- | --- |
| Obligation · [base S2, S7](assertions.md#refinement) | Exact allocation with functional observation passes. Test active read-only invariance together with effect transfer. Contextual β has restrictions and both negative tests. Test total expansion within embedded λ_lab. |
| Conjecture · [S8](concurrent.md#judgements) | General total lifting is false. Test pure uniformity at the original standard threaded heap table. Standard sequential S8 is proved. |
| Conjecture · [M9](assertions.md#ghosts) | Removal that absorbs a reset suffices. Test derivability from precision alone without global availability or additional schemas. |
| Conjecture · [L1](concurrent.md#laws) | Semantic threaded and pool equality hold under the listed independence and ownership conditions. Can the original syntactic rules derive them? |
| Conjecture · [nominal C1–C3](assertions.md#morphisms) | For typed C2 with allocation require one derivation on the original syntax over all input sizes. For all-partial C3 test effect algebras without identity laws. Specify the class of varying models for C1. |
| Conjecture · [lexical expressions](sequential.md#lexical) | Does λ_iter prove extra equations on standalone paper expressions? Region reflection is proved. |
| Conjecture · [pool uniformity](corrections.md#pool-uniformity) | Transfer at a specified position holds with finite branching up to renaming. Test local actions with infinitely many successor classes. The full order already fails on infinite marked interaction. |
| Comparison · [native languages and memory](integration.md) | Test faults under CFG padding, infinite behavior and generation of permitted byte requests. Finite mixed Sail replay works with the ownership or mutex discipline. The SQLite comparisons specify separate symbol, ABI and environment premises. |
| Comparison · [institutions](integration.md#which-models-does-a-comparison-quantify-over) | Compare consequence over all categorical and all monadic backgrounds on the same base. The image theorem covers representable backgrounds. A model outside the image can satisfy exactly the same equations. |
| Research · [RA](assertions.md#ra) | Extend bracketed lock translation to nested or unbalanced operations. Maximality of a compositional order and adequacy for Dvir, Kammar and Lahav remain open. Separate the [later history questions](corrections.md#history-frames-and-erased-results-at-b387723). |
| Research · [concurrent semantics](concurrent.md#adequacy) | Choose observations for escaping children, open deadlock and private spins. Treat a changed observer as a new question. |

### Results published after the replay

The guides below describe further proofs on 16 December 2026.
These results are **outside** the replay and single-import
counts above. The first three references point to `56a506b`.

- [Varying models](https://github.com/hiloopai/silmaril-lean/blob/56a506b23b78413488eeb198db9040783a128804/docs/projects/compilers/ssa-morphism-models.md).
  `not_C1` uses one common allocation equation over a class
  containing the standard heap. A standard typing obstruction
  refutes completeness. Typicality asks the reverse question.
  `Entailments.probe_iff` encodes an entailment as a pure
  jump equation.
- [Typed C2 for dependent allocation chains](https://github.com/hiloopai/silmaril-lean/blob/56a506b23b78413488eeb198db9040783a128804/Silmaril/SSA/TypedCompleteness/ChainEquations/README.md).
  `typed_iff` handles different chains retaining every cell,
  with no bound on live private names. Mixed programs that
  can also read, update or free cells remain a separate test.
- [Infinite branching](https://github.com/hiloopai/silmaril-lean/blob/56a506b23b78413488eeb198db9040783a128804/docs/projects/ssa-local-divergence.md).
  `choices_at` tests unframed outcomes at active instructions.
  `critical_choices` narrows a hypothetical failure to one
  instruction with infinitely many relevant nominal outcomes.
  Reachability starts at the switched pool in a source
  context. Existence of such an obstruction under locality
  remains open here.

Four more comparisons are available at `0393f01`.

- [Initialized raw RA](https://github.com/hiloopai/silmaril-lean/blob/0393f01bc8c7959fbbd5785dd75f4e6bcd6ccff8/docs/projects/compilers/ssa-v2/comparisons/ra.md#from-one-view-and-an-empty-heap).
  `program_reaches` starts with one view and an empty heap.
  `six_reachable` separates all six exact laws at a locally
  current part and on a whole where the reader is stale on
  another cell. Both variants are safe. Dropping the unused
  acquire read adds reply 0 to the later read. See the
  [public import test](checks.md#when-a-raw-read-preserves-the-entire-store).
- [Lock handoff](https://github.com/hiloopai/silmaril-lean/blob/0393f01bc8c7959fbbd5785dd75f4e6bcd6ccff8/Silmaril/SSA/RALockTranslation/README.md).
  `handoff_store` tracks an adjacent fork, release, take and
  join. An arbitrary intervening schedule needs its own proof.
- [Base stoup expansion](https://github.com/hiloopai/silmaril-lean/blob/0393f01bc8c7959fbbd5785dd75f4e6bcd6ccff8/docs/projects/compilers/ssa-v2/comparisons/base-stoup-expansion.md).
  For embedded code, `Extract.real_reg` and `real_lab` give
  reverse stoup β with exact mode and effects from typings
  excluding `roInv`. A ghost observation defeats even
  partial typing after a value-let expansion.
- [All-partial C3](https://github.com/hiloopai/silmaril-lean/blob/0393f01bc8c7959fbbd5785dd75f4e6bcd6ccff8/docs/projects/compilers/ssa-morphism-grades.md).
  Changing the designated identity alone preserves C3.
  A context-indexed family with all three predicates,
  weakening stability and a self-join bound suffices.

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
