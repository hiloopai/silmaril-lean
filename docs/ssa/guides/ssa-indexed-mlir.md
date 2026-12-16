# Regionless MLIR and indexed SSA

**Neel Krishnaswami** wrote λ_iter and the lexical and ordinary SSA
calculi in *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `notes/lambda-iter-and-eec.md` §1, `notes/ssa.md` §§1–4 and the
[notice](../../../NOTICES/KrishnaswamiSSA/README.md). The original λSSA
account is by Jad Ghalayini and Neel Krishnaswami,
[The Denotational Semantics of SSA](https://arxiv.org/abs/2411.09347v2).
The packet compiler and comparisons below are new Silmaril work using the
[existing pure MLIR compiler, models and execution theorems](mlir-ssa.md).
They make no changes to the source calculi.

## Compiler contract

The [SSA header](../../../Silmaril/SSA/IndexedKrishnaswami/MLIR.lean)
exports `SSA.Indexed.MLIR.term`, `emit`, `tree` and `graph`.
Each application forms a packet of operands, applies the original pure
symbol at its full profile and projects the requested result slot.
`allIndexed` uses indexed syntax throughout. `mixed` selects the native
spelling at arities zero and two. A caller may supply any permitted
spelling for each arity.

`term_expand` and `emit_expand` prove equality with the existing binary
compiler for every layout. `tree_expand` gives the lexical branch to
the only exit. `graph_correct` checks the [flat realization](ssa-indexed-regions.md)
up to provable lexical equality after nesting. This last translation uses
noncomputable strict erasure. The compiler handles expression trees and
total pure operations. It need not preserve sharing, a machine cost
model or an effectful evaluation schedule.

## Equivalence and validation

The [Calculi header](../../../Silmaril/Calculi/IndexedKrishnaswami/Thms.lean)
can import both the SSA compiler and the native λSSA execution bridge.
It uses the same namespace.

- `Normal` consists of classes of [indexed expressions](ssa-indexed-krishnaswami.md)
  with identical expansion, restricted to the binary compiler image.
  Image membership is a proposition. Both ordered interfaces remain in
  the sentence. Packed types alone need not reveal their arities.
- `blocks` gives a bijection for every spelling profile.
  `blocks_emit` and `sentence_emit` identify its forward action with
  the direct indexed compiler whenever a layout is supplied.
- `mlirIso`, `intrinsicIso`, `lambdaSSAIso` and `institutions`
  give natural isomorphisms to regionless MLIR and the canonical binary
  intrinsic and λSSA presentations. Models are total interpretations of
  the primitive operations. `reduct` identifies the entire model functor
  on each arrow with ordinary symbol restriction. Readback on the image
  uses classical choice.
- `exits_iff` characterizes execution by the unique packed answer at
  exit zero. `validate` also accepts independently supplied candidates
  outside the image when their exit relations agree with the emitted
  code. `valid_iff` gives a complete comparison by literal tree equality
  for validity in **all** models of uninterpreted regionless operations.
  In a fixed model, additional equations can hold.
- `validate_interpretation` transports equations along operation
  substitutions. `validate_expansion` also covers a core equation
  expanded into expressions with isolated regions. These statements do
  not assert an inverse for arbitrary operation expansions.

The MLIR isomorphisms apply to the canonical pure block image. They do
not cover arbitrary effectful SSA regions, CFGs, memory, unrestricted
MLIR text or isolated-region dialects. The tree and flat compiler
correctness results use the native region equations, independently of
the image restriction.

## Check

```sh
lake --wfail build +Silmaril.Calculi.IndexedKrishnaswami.Checks
lake env leanchecker --fresh Silmaril.Calculi.IndexedKrishnaswami.Thms
make check CHECK_TARGETS=+Silmaril.Calculi.IndexedKrishnaswami.Checks
```
