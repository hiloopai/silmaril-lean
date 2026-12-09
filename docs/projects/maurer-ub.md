# Partial Maurer computers and machines

Import [`Silmaril.Semantics.MaurerUB`](../../Silmaril/Semantics/MaurerUB.lean).
The namespace has the same name. It extends the [total Maurer models](../maurer-machines.md)
and uses the [MaurerWP](maurer-wp.md) transition, execution and refinement semantics.

## What is partial?

Bergstra and Middelburg give total operations in [*Maurer Computers with
Single-Thread Control*, §2](https://pure.tue.nl/ws/files/1848736/200517.pdf)
and [*On the Operating Unit Size of Load/Store Architectures*, §§3–4](https://arxiv.org/pdf/0711.0838v2).
The second paper reads a Boolean cell after an action and also uses an external
undefined state for thread application. The PDF hashes are in
[references.bib](../../references.bib). Input-dependent undefined operations,
refinement and the categories here are library constructions. Execution covers
finite words without branching or divergence.

[Computer](../../Silmaril/Semantics/MaurerUB/Defs.lean) retains memory,
base, admissible states, splice closure and finite variability. Its fourth
component is an indexed family `step : Op → State → Option State`.
`Computer.O` is its extensional image. For a literal set of partial
functions, `ofOperations` uses the functions themselves as identities and
`ofOperations_O` recovers the set. Keeping the index type separate allows
distinct functions to become equal under restriction without merging labels.
`Machine` adds instruction names and their interpretation as operation–cell
pairs, with the core's nonempty-memory and Boolean invariants.

Both `run` functions use `MaurerWP.run`. A defined update returns `some t`.
An undefined update returns `none` and aborts the word. `reply` reads in
the post-state, and `replies` returns the entire Boolean list or `none`.
[The execution laws](../../Silmaril/Semantics/MaurerUB/Thms.lean) identify
failure of either observation with UB and propagate it through every suffix.
An error can be recorded in a defined state. The
[two-flag example](../../Silmaril/Semantics/MaurerUB/Examples/Thms.lean)
signals and clears such an error. Two aliases signal the same error but read
different cells. Clearing an absent error is UB.

## Maps and comparisons

* [Strict homomorphisms](../../Silmaril/Semantics/MaurerUB/Category/Thms.lean)
  relabel states and operations, preserving and reflecting UB. Machine maps
  also preserve interpretation on operations and observable replies.
  Both total embeddings are fully faithful with explicit inverse maps on
  hom-sets. [Recovery](../../Silmaril/Semantics/MaurerUB/Recovery/Thms.lean)
  returns the original total objects literally. In the other direction,
  everywhere-defined transitions give a projection that identifies equal
  functions. Injectivity of the operation table gives an isomorphism.
* Successful paths retain whole words. Embedding total paths has a strict
  inverse. The forgetting, interpretation and path transport squares commute
  as functor equalities. Only operations defined somewhere affect fullness
  and faithfulness of interpretation. The [sink category](../../Silmaril/Semantics/MaurerUB/Sink/Thms.lean)
  adds an absorbing UB object and contains successful paths fully faithfully.
  Every operation labels a loop there, so all aliases and missing names matter.
* [Silent extension](../../Silmaril/Semantics/MaurerUB/Comparison/Thms.lean)
  commutes strictly with embedding on nonempty memory. Padding adds a fresh
  cell and returns false on defined steps. The square for padded extension
  commutes by `Computer.embeddingExtensionIso`, including naturality on
  morphisms. The total construction conjugates operations while the partial
  construction retains their identities.

## Refinement and least models

Fix the layout, names, interpretation and encoding. `withStep` changes only
the operation table. `MaurerWP.Submodel m n` means that `n` preserves every
defined transition of `m` and may resolve UB. Successful paths embed
faithfully, and their final states and replies are preserved.

[Restriction and leastness](../../Silmaril/Semantics/MaurerUB/Refinement/Thms.lean)
operate on operation–input pairs. `mask` enables whole operations. An
independently chosen instruction table is realizable precisely when names
sharing an operation have equal partial updates (`realizable_iff`).
`requests` translates words to operations before computing the footprint.
For feasible final-state requirements, `least_defined` characterizes the
result by closing the visited instruction–input pairs under aliases.
`satisfies_iff` characterizes all sufficient submodels below the fixed
reference. This makes no minimality claim across unrelated references.
`total_withStep` and `total_requests` identify the specialization to
embedded machines with the public WP bridge.

## Checks

From the repository root with its pinned toolchain and dependencies, run

```sh
lake build --wfail +Silmaril.Semantics.MaurerUB +Silmaril.Semantics.MaurerUB.Audits
make check CHECK_TARGETS='+Silmaril.Semantics.MaurerUB +Silmaril.Semantics.MaurerUB.Audits'
```

[Audits](../../Silmaril/Semantics/MaurerUB/Audits.lean) imports the example
proofs, checks executable replies and rejects transitive axioms outside
`propext`, `Classical.choice` and `Quot.sound`.
