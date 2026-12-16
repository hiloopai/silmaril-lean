# SSA topic guides

[SSA home and source revisions](../README.md) ·
[Claim ledger](../ssa-v2/README.md) ·
[Detailed comparisons](../ssa-v2/comparisons/README.md)

For Neel Krishnaswami’s *ssa-v2*, choose a
[revision](../README.md#choose-a-source-revision) before copying an import.
Use the guides below for specific constructions and for Silmaril proofs
that connect the source calculi to other languages and models.

## Writing and translating programs

- Start with the [language diagram](ssa.md), [named terms](ssa-label-syntax.md),
  [regions and programs](ssa-region-syntax.md) and [concurrent syntax](ssa-concurrent-syntax.md).
- Follow a translation through [native syntax and substitution](ssa-krishnaswami-bridge.md),
  [sharing](ssa-sharing.md), [closure conversion](ssa-closure.md) and
  [infinite control-flow paths](ssa-closure-paths.md).
- Compare [block parameters](ssa-parameters.md), [label scope in LambdaGraph](ssa-parameters-lg.md),
  [φ nodes](ssa-phi-view.md), [the nesting tree](ssa-nesting.md) and [block order](ssa-reorder.md).
- For λRTL normalization, choose [named regions](rtl-ssa-version-equivalence.md)
  or [positional λSSA](rtl-ssa-positional.md). See [adequacy](rtl-ssa-adequacy.md)
  for the observations that survive normalization.

## Equations and models

- Find the [λSSA paper and theorem correspondence](lambdassa-theorem-crosswalk.md),
  [source equations](ssa-equations.md), [native equations](ssa-native-equations.md),
  [two forms of iteration](lambdassa-raw-iteration.md) and [categorical reflection](ssa-categorical-reflection.md).
- Separate [lexical equations](ssa-lex-equations.md), [reflection at regions](ssa-lexical-reflection.md)
  and [reflection at expressions](ssa-expression-reflection.md).
- Compare [graded iteration](ssa-graded-iteration.md), [higher-order EEC†](ssa-higher-eec.md),
  [Freyd actions](ssa-freyd-action.md), [Kleisli models](ssa-kleisli-image.md)
  and [undefined behaviour](ssa-ub.md).
- Test semantic consequence [on the same base](ssa-same-base-consequence.md),
  [in a finite example](ssa-finite-consequence.md), [without assumptions](ssa-unconditional-consequence.md)
  and [in the ideal model](ssa-principal-consequence.md).

## Institutions and indexed syntax

- Use the [institution atlas](ssa-institution-atlas.md) to choose signatures,
  sentences and models. See [equational institutions](ssa-freyd-institution.md),
  [compiled SSA](ssa-compiled-institution.md), [separation contracts](ssa-institution-adapters.md)
  and [concurrent separation logic](ssa-separation-institution.md).
- Expand [finite products and sums](ssa-indexed-products.md) in
  [Krishnaswami’s calculi](ssa-indexed-krishnaswami.md), [strict and ANF trees](ssa-indexed-strict.md),
  [lexical and ordinary SSA](ssa-indexed-regions.md) or [concurrent syntax](ssa-indexed-concurrent.md).
- Compare [LetIter and λSSA](indexed-lambda-ssa.md), [nested regions](indexed-lambda-ssa-nested.md)
  and [flat graphs](indexed-lambda-ssa-flat.md), including
  [faults and pending calls](indexed-lambda-ssa-flat-faults.md) and [infinite paths](indexed-lambda-ssa-flat-infinite.md).
- For parallel binders, see [LetPar and LetParCase](ssa-indexed-parallel-lower.md)
  and [LetParIter](ssa-indexed-parallel.md).

## MLIR validation

- Choose the [MLIR translation](mlir-ssa.md), [control flow](mlir-ssa-cf.md) or
  [indexed control flow](mlir-ssa-cf-indexed.md).
- Check [regionless operations](ssa-indexed-mlir.md), [isolated bodies](ssa-indexed-mlir-regions.md)
  and [relational models for regions](ssa-indexed-mlir-regions-relational.md).
- Validate [ordered effects](mlir-ssa-ordered-effects.md), [loops](mlir-ssa-ordered-loops.md),
  [nonreturning paths](mlir-ssa-ordered-traces.md), [captured values](mlir-ssa-ordered-captures.md)
  and [nested captures](mlir-ssa-recursive-captures.md).

## Assertions and implementations

- Prove [Hoare triples for control-flow regions](../control-flow.md) and compare
  the exits of SSA blocks, register transfers and two x86 windows.
- Compare [structural rules](ssa-base-structure.md) and [conservativity](ssa-conservativity.md)
  with [powerset structural rules](ssa-powerset-structural.md) and [finite powerset proofs](ssa-powerset-c1.md).
- Check [implementation morphisms](ssa-implementation-maps.md),
  [point tests](ssa-morphism-oracle.md), [grade requirements](ssa-morphism-grades.md),
  [model equations](ssa-morphism-models.md) and [cell contracts](ssa-morphism-cells.md).
- Check rewrites at [restrictive exits](ssa-restrictive-exits.md) and
  [sequential heap exits](ssa-sequential-exits.md). See [primitive exchange](ssa-finite-exchange.md)
  and the [dead-store counterexample](ssa-dead-store-premise.md).
- For havoc, separate [representation](ssa-representation-havoc.md),
  [independence from inner equations](ssa-havoc-independence.md)
  and [outer laws](ssa-havoc-outer.md).

## Threads and pools

- Look up [concurrent separation logic](ssa-csl-audit.md), [refined substitution](ssa-refined-concurrent.md),
  [equation soundness](ssa-outer-soundness.md), [effects](ssa-effect-results.md),
  [determinism](ssa-deterministic-rule.md) and [preservation of typing](ssa-thread-s7.md).
- Check [total exits](ssa-total-exits.md), [pure loop uniformity](ssa-uniform-exits.md),
  [allocation](ssa-allocating-exits.md), [heap cycles](ssa-heap-cycles.md),
  [exchanges](ssa-heap-exchanges.md) and [total rewrites](ssa-heap-total.md).
- Distinguish [closed-pool safety](ssa-closed-pool-safety.md), [open observations](ssa-pool-comparison.md),
  [contexts with holes](ssa-context-holes.md), [pool contexts](ssa-pool-contexts.md),
  [fixed frames](ssa-fixed-frame.md) and [bound names](ssa-pool-names.md).
- From [trees and resumptions](ssa-resumption-model.md) or [bounded nominal resumptions](ssa-nominal-resumptions.md),
  compare [safe-tree bisimulation](ssa-pool-bisim.md) with the
  [unsafe divergence counterexample](ssa-pool-bisim-counter.md).
- Study [traces](ssa-pool-traces.md), [merging steps](ssa-merge-runs.md),
  [deadlock](ssa-deadlock-outcomes.md), [autonomous divergence](ssa-local-divergence.md)
  and [fairness](ssa-fair-pools.md). See [pool uniformity](ssa-pool-uniformity.md),
  [local uniformity](ssa-local-pool-uniformity.md) and [thread counterexamples](ssa-thread-counterexamples.md).

## Memory and release/acquire

- Choose [memory dialects](ssa-memory-dialects.md), [whole-cell types](ssa-typed-memory.md)
  or [ghost instructions](ssa-exec-ghost.md).
- Inspect [local heap models](ssa-heap-local.md), [accessibility](ssa-heap-accessible.md),
  [typicality](ssa-heap-typicality.md) and [visibility after release](ssa-heap-interference.md).
- Compare [release/acquire and sequential consistency](ssa-ra-model-bridge.md),
  [typed rewrites](ssa-outer-soundness-ra.md) and
  [atomic histories and fault freedom](../README.md#choose-a-source-revision).
