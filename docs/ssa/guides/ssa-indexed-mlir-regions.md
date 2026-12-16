# Isolated MLIR bodies in indexed and binary SSA

**Neel Krishnaswami** wrote the λ_iter, lexical SSA and ordinary SSA
development in *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `notes/lambda-iter-and-eec.md` §1, `notes/ssa.md` §§1–4 and the
[notice](../../../NOTICES/KrishnaswamiSSA/README.md). For the earlier λSSA
calculus see Jad Ghalayini and Neel Krishnaswami,
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2).
The compiler, separating model, institution comparisons and counterexample
below are new Silmaril work. They extend the
[regionless comparison](ssa-indexed-mlir.md) without changing the port.

## Which programs correspond?

Take the [pure MLIR expression language](../../../Silmaril/SSA/MLIR/Institution/Defs.lean)
with `withRegions := true`. Each body is one block with its own ordered
parameters and yields. It can contain operations with further bodies. The
operation receives a function for each body and may ignore it or call it
multiple times on different inputs. The semantics is total. A body cannot
read the enclosing block's variables.

At a fixed pair of data interfaces, these blocks correspond **bijectively**
to all first-order MLIR expression blocks over the generated signature. In
SSA the comparison uses the existing compiler's canonical fragment at that
signature. Both directions transport equations, satisfaction and reducts.
The result requires a standard interpretation of the generated function
operations. An explicit counterexample below shows why.

## Try a nested call

Import the [public header](../../../Silmaril/Calculi/IndexedKrishnaswami/Regions/Thms.lean).
In this example `invoke b` applies a symbol with the input as operand and
`b` as its isolated body. The model `toggle` passes the negation of the
operand to the body. Two nested invocations return the original input.

```lean
import Silmaril.Calculi.IndexedKrishnaswami.Regions.Thms

open SSA.Indexed.MLIR.Regions
open Boundary (law invoke identity toggle)

private def twice := law (invoke (invoke identity))

example (b : Presentation) :
    (b.room _).Sat ⟨Packed.pack toggle⟩ (b.sentences _ twice) := by
  rw [b.satisfaction, Packed.unpack_pack]
  exact Boundary.toggle_twice
```

Choose `.binary .intrinsic` for Krishnaswami's λ_iter terms,
`.binary .lambdaSSA` for extrinsically typed λSSA regions, or
`.spelling d` for binary, unary/binary, indexed or mixed expression syntax.
For the [older indexed calculi](indexed-lambda-ssa.md), select
`.extrinsic .lambdaSSA d` or `.extrinsic .letIter d`.
The [checked clients](../../../Silmaril/Calculi/IndexedKrishnaswami/Regions/Checks.lean)
also reverse a heterogeneous triple in the second of two regions. The
first region has no parameters or yields.

## What is compiled?

1. `target S` adds sorts for functions from parameter assignments to
   single yields. The symbols are projections, ordinary calls and
   pointwise lifted calls. None contains a body as data.
2. `direct` compiles an outer term. `freeze` compiles an isolated yield
   into a function-valued expression. `order` puts operands first, then
   the yields of each region in slot order. Even a region with no yields
   keeps its place in the original symbol profile. A function of zero
   parameters is distinct from a data value.
3. `standard M` interprets those sorts as full function spaces and
   reassembles the callbacks. `denote_freeze` and `freeze_subst` prove
   independence from the ambient assignment and substitution.
   `direct_subst` handles substitution at the outer inputs.
4. `emit layout` feeds the resulting block to the indexed SSA compiler.
   `emit_expand` proves literal equality with the binary compilation.
   `SSA.Indexed.MLIR.mixed` uses the native empty and pair forms and
   indexed syntax elsewhere. `allIndexed` uses indexed syntax throughout.
   Profiles without a layout for every arity still represent the
   binary expansion by quotation.

## Native indexed λSSA and LetIter

`Extrinsic.lambdaSSA.emit d (lower u)` and
`Extrinsic.letIter.emit d (lower u)` produce independently typed
[Isotope surface syntax](../../../Silmaril/SSA/IndexedLambdaSSA/Defs.lean).
The existing quotation can spell wide packets using nested pairs.
`Extrinsic.region_typed` and `Extrinsic.iter_typed` prove the precise
judgments for those representatives.

`Extrinsic.class_eq_written_iff` recognizes any other representative
by equality of binary expansion. This test alone makes no assertion
about the candidate's surface typing. `Extrinsic.region_eval` and
`Extrinsic.iter_eval` prove the exact native result for every such
spelling. The clients exercise nested calls and a heterogeneous triple.

## Choose the comparison

All names below are in `SSA.Indexed.MLIR.Regions`.

| Need | API and guarantee |
| --- | --- |
| Raw blocks | `syntaxFunctor` is full and faithful. `firstOrder` and its inverse operate on the entire data-to-data interface of `target S`. `equation_map` and `standard_reduct` commute with the signature functor `signatures`, even for maps identifying sorts. |
| Packed interpretations | `Packed` assigns arbitrary total functions on binary packets. `Packed.callbacks` converts parameters, yields **and** the family of regions. `pack` and `unpack` are inverse and commute with reducts. |
| Existing MLIR institution | `Presentation.iso` is a natural isomorphism of room functors over the full source signature category. `institutions` packages it in coINS. `compare` gives the direct isomorphism between two SSA presentations. `rename_sentence` and `reduct` identify both actions. |
| Non-discrete models | `Observable.institutions` uses the packed models on both sides. `Observable.transports_iff` characterizes the arrows equally by commuting with definable MLIR blocks and by transporting native exits. `native_reduct` acts on the functions as well as the models. |
| Translation validation | `exits_iff` gives the unique packed answer at label zero. `validate` accepts arbitrary λSSA candidates with certificates equating their exit relations to the compiled ones. `validate_interpretation` handles the existing MLIR operation interpretations. |
| Wider first-order interfaces | `Ambient.compile` includes data equations among all equations with standard models. `Ambient.morphism`, `toBinary` and `toIndexed` transport models forward to unrestricted first-order presentations and sentences back. |

`Presentation.sentences` retains both ordered interfaces. Its operands
are the existing binary code subtypes or indexed expansion classes
restricted to that same binary image. Readback uses classical choice.
`blocks_emit` identifies the forward map with the direct compiler.
Satisfaction compares native exits from the two codes, independently of
readback. For [lexical and ordinary SSA](ssa-indexed-regions.md),
`graph_correct` relates the strictified flat program after nesting to
the single-exit tree by Krishnaswami's provable region equality.
The [relational comparison](ssa-indexed-mlir-regions-relational.md)
proves the corresponding institution isomorphisms for λ_lab, tree and
flat SSA under that coarser equality.

## Limits and completeness

- `Probe.reify` reconstructs a term by running each body on its formal
  parameters in a context-indexed model. `valid_emit` makes literal
  equality of compiled terms complete for equations valid in **all**
  total source models. It is not a decision procedure for a fixed
  dialect with extra laws.
- `valid_target` gives the same universal validity with arbitrary
  first-order interpretations. Pointwise satisfaction is stronger.
  [`Boundary.no_reduct`](../../../Silmaril/Calculi/IndexedKrishnaswami/Regions/Boundary.lean)
  rules out **any** reduct preserving and reflecting every translated
  equation for one small dialect. Its Boolean target model tags
  projections and lifted calls differently. A single call acts as the
  identity, yet substituting that identity inside the callback changes
  the result. No source interpretation can do this.
- The original MLIR model categories are discrete. The observable
  extension permits non-injective carrier maps on data. It requires
  preservation on definable blocks and makes no claim about applying a
  non-invertible map to arbitrary higher-order arguments.
- Function spaces are semantic sorts. There is no machine representation
  or cost guarantee. The compiler targets pure expression trees and may
  duplicate work. Effectful or capturing bodies, multiple-block control
  flow, memory, divergence and unrestricted MLIR text fall outside this
  isomorphism. A zero-result operation has no selectable expression
  result. For branching see the separate [CF comparison](mlir-ssa-cf-indexed.md).

## Check

```sh
lake build --wfail +Silmaril.Calculi.IndexedKrishnaswami.Regions.Checks
lake env leanchecker --fresh Silmaril.Calculi.IndexedKrishnaswami.Regions.Checks
make check CHECK_TARGETS=+Silmaril.Calculi.IndexedKrishnaswami.Regions.Checks
```
