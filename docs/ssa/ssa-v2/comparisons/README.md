# Compare an SSA claim with its Lean statement

[SSA home and revisions](../../README.md) · [Topic guides](../../guides/README.md) ·
[Coverage by note](../release.md#claims-in-the-28-notes) · [Decisions at the original pin](../current.md)

Claim numbers in **Neel Krishnaswami’s** *ssa-v2* are local to a note and
a model. For example, S7 in the base rules asks about preservation of typing
for an equation. The [threaded S7](../../guides/ssa-thread-s7.md) has its own
rules and hypotheses. Use the [section index](../sections.tsv) to locate
the original statement, then the comparisons below for exact scope and
public proof names.

## Comparing revisions

- The [comparison of atomic proofs at `1e57f9a6`](protocols-1e57f9a6.md) explains when
  a triple can use fewer known names, why some new triples have no
  proof under the old rule and what a returning pool guarantees.
- [Shared memory and program equality at `bed92cca`](dec16-latest.md)
  compares ownership, erasure and safety with the [earlier account
  at `97309f8`](revisions-dec16.md) and identifies the
  [open questions in the base calculus](dec16-latest.md#what-stays-open-in-the-base-calculus).

## Calculi and implementations

- [Foundations](foundations.md) and [translations](translations.md)
  relate λ_iter, λ_lab and EEC†. Compare [lexical](lexical.md)
  and [ordinary SSA](ordinary.md) separately.
- [Assertion transformers](transformers.md), [powerset flowcharts](powerset-flowcharts.md),
  [owned resources](resources.md), [actions](actions.md) and
  [heap ownership](heap-ownership.md) describe the models.
- [Implementation maps](implementations.md) and [images of data and logical sorts](data-implementation.md)
  track derivations and observations across signatures.
- For M9, see [loop reset by simulation](reset-simulation.md),
  [typing hypotheses](reset-reflection.md), [separation in the base calculus](reset-separation.md)
  and [the standard heap](standard-reset.md).

## Weakening and insertion in the base calculus

Start with the [rules](rules.md) and the [remaining record equations](../release.md#base-19-record-equations).
For S2, the main issue is a name that must stay fresh when a variable is added.

- [Replacement](base-preservation.md), [parameterized replacement](base-parameters.md),
  [one location](base-address-test.md), [constant labels](base-abstraction.md)
  and [discarded names](base-discard-name.md).
- [Call domains](base-call-domain.md), [escaping names](base-escape.md),
  [live names](base-live-names.md), [ghost footprints](base-footprints.md)
  and [protected names](base-protected-names.md).
- [Testing the producer alone](base-producer-test.md),
  [switching producers](base-inhale-new.md), [recovering grades at a restricted exit](base-exit-guard.md)
  and [unit observations](base-coarse-observe.md).
- [Isolated cells](base-isolated-cell.md), [allocation keys](isolated-allocation-keys.md),
  [ghost transfers](ghost-key-transfer.md) and [observations before release](stage-isolated-observations.md).

For S4, compare the [insertion test](base-insertion.md) with the
[counterexample adding one action to the built-in contracts](base-extra-action.md).

## Typing both sides of a base equation

The [S7 rule table](base-s7.md) and [endpoint typing theorem](base-endpoints.md)
distinguish a premise required by a rule from one recovered from the equation.

- [Contextual β](base-contextual-beta.md), [projection and value β](base-root-beta.md),
  [introducing a binder](base-bind-beta.md), [opening a binder](base-value-expansion.md)
  and [expanding a label binding](base-stoup-expansion.md).
- [Active invariants](base-invariant.md), [loop unfolding](base-fix-beta.md),
  [folding](base-fold-loop.md), [naturality](base-loop-naturality.md) and
  [parallel threads](base-par-beta.md).
- [Changing exits](base-change-exits.md), [total typings](base-total-exits.md),
  [replacement endpoints](replace-endpoints.md) and [the necessary specification typing](replace-failure.md).

## Concurrency and release/acquire

- [Two threads](parallel.md), [segments and pools](traces.md), [contexts](contexts.md)
  and [nonblocking along a finite path](nonblocking-paths.md).
- [Lock annotations (R1 and R1′)](lock-annotations.md). Two programs
  erase to the same code and agree in typed scheduler contexts, yet
  leave different lock tables.
- [Equality of SC thread trees on valid runs (§4.15, row 4)](run-cong-interface.md).
  The [typed rules](eqsem-runs-rules.md) derive sequencing and feedback
  congruences for regions and labels from any such equality.
- [Loop simulation with one total round body](loop-total-round.md).
  Either total typing suffices for a private conversion with several
  outcomes. Workers can create threads after the root posts feedback.
- [Effectful loop simulation with live detached workers](loop-detached.md).
  Compare both directions of the aggregate square, including several
  conversion outcomes, on SC and non-atomic release/acquire runs.
- [Who can acquire a fresh SC token (§4.15, T0 and X-one)](round-sides.md)
  covers selected descendants, results and the exception for untyped child returns.
- [Replaying SC observations through a solo return (§7.14)](deterministic-through.md).
  Compare the two endpoint conditions, their refinement laws and the
  converse below a deterministic thread.
- [A waiting child and the original T4–T5 rules](deterministic-through-bind.md)
  explains why a parent return need not give an autonomous end of the pool.
- [Read-only observations at a join (N5)](join-invariant.md). A pool
  can behave like a return even when the handle formula is too weak
  to prove that the initial heap value is preserved.
- [Havoc and allocation](havoc-allocation.md) and [deriving the concurrent laws](havoc-derivations.md).
- [Release/acquire refinement](ra.md), [fixed frames](ra-order.md)
  and [closed trace inclusion](ra-dkl.md).
- [History compression](ra-f.md), [program agreement](ra-programs.md),
  [release writes](ra-release.md), [alternating reads and writes](ra-sequence.md)
  and [write–write elimination](ra-overwrite.md).
- [Compare-and-swap outcomes](cas-outcomes.md) and
  [why an ignored CAS can change a later reply (§8.1)](cas-discard.md).
  Compare these machine steps with [Krishnaswami’s resource triples](../krishnaswami-cas.md#compare-and-swap).
