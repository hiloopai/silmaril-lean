# MLIR and Neel Krishnaswami’s SSA calculi

**Neel Krishnaswami** developed the intrinsic syntax used here in *ssa-v2*,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `lean/SSA/Iter/Syntax.lean`, *λ_iter, EEC with iteration, and the
label calculus* §§1–3, *λ_SSA, ordinary SSA, and the label calculus*
§§1–3, and the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The MLIR translations and correspondence proofs are new Silmaril work.
They make no corrections to the source. The native λSSA calculus follows
[Jad Ghalayini and Neel Krishnaswami](https://arxiv.org/abs/2411.09347v2).

## Pure dialects

Import [the intrinsic translation](../../../Silmaril/SSA/MLIRSSA/Thms.lean)
or [native execution](../../../Silmaril/Calculi/MLIRSSA/Thms.lean).
Names are in `Silmaril.MLIRSSA`.

* `sig S` uses each MLIR sort as a base type and each full operand/result
  profile and symbol as one pure instruction. `packet`, `gather` and
  `select` implement ordered heterogeneous tuples. Zero slots give unit,
  one gives the slot itself, two give a pair, and longer tuples associate
  to the right. `block` compiles MLIR expression tuples into intrinsic
  λ_iter. `region` compiles through native LetIter to λSSA.
* `instr M` is the graph of a total operation on encoded assignments.
  `block_eval_iff` and `region_eval_iff` characterize all finite returns.
  `region_typed` gives native typing. `validate` compares independently
  supplied regions using their finite exits in a chosen model.

The pure expression semantics can recompute a multi-result producer when
several projections are demanded. It can omit unused producers. It carries
no execution count, side effects, faults, or memory ordering guarantees.

## Exact institution isomorphisms

Import [the institution](../../../Silmaril/Calculi/MLIRSSA/Institution/Thms.lean).
The signature category is the existing MLIR `Signature false`. Its arrows
preserve slots and may identify sorts or symbols. The signature equivalence
is the identity, retaining the typed profiles. We do not try to recover
profiles from the endpoints of an arbitrary SSA signature.

* `BinaryModel.iso` compares all total binary operations with MLIR models,
  in both directions on discrete categories. The inverse laws use
  [`prodEquiv`](../../../Silmaril/SSA/IndexedProducts/Values.lean) and the
  uniqueness of a function on the empty family of region slots.
  `indexed_reduct`, `ofIndexed_reduct` and `Backend.reduct` identify the
  model action with ordinary symbol restriction.
* `termModel` uses MLIR terms as values. `reify` and `valid_iff` show that
  evaluation on variables distinguishes any two different expression tuples.
  Therefore `block_injective` and `region_injective` recover the source
  literally at a fixed interface, even after native compilation.
* Choose `Backend.intrinsic` or `Backend.lambdaSSA`. A `Normal` term is
  actual target code with a proof of image membership. A `Sentence` also
  retains both profiles. `blocks` and `sentences` are two-sided
  equivalences. Their inverse uses choice and supplies no decision procedure
  for image membership. Signature change reads back the term, renames it
  and recompiles it. Satisfaction executes the code directly under the
  binary model's indexed interpretation.
* `Backend.iso` is a natural isomorphism into rooms. `Backend.institutions`
  lifts it to coINS. `intrinsicLambdaSSA` compares the two targets.
  These results concern canonical expression code. Raw SSA lets, loops,
  arbitrary branching and unconstrained native primitive relations are
  outside this equivalence.

## Dialect lowering

[`core`](../../../Silmaril/SSA/MLIRSSA/Core.lean) retains the empty-region
profiles of any isolated dialect. This includes the library's positive-width
signless `arith.constant` and unflagged `arith.addi`, `arith.subi`,
`arith.muli`. The scoped `apply` operation belongs only to the full dialect.

`Backend.isolated` is a comorphism along regionless inclusion.
`Backend.coreMorphism` goes from the full institution to the canonical
fragment by restriction. `validate_interpretation` and `validate_expansion`
compare satisfaction under actual MLIR operation interpretations, including
expansions of core operations into expressions with isolated regions.
No inverse is asserted for general expansions.

## Control flow

The ordered interface for stateful dialects is the existing
[`Silmaril.MLIR.CF.Ordered.Cfg.run`](../../../Silmaril/SSA/MLIR/CF/Ordered/Defs.lean).
A body supplies one computation in the chosen monad on a typed input
environment. Its returned environment is the scope for the terminator.
`br` and `condBr` pass typed arguments in order. The target block sees
the edge arguments followed by the invariant entry arguments. Fuel counts
blocks and exhaustion returns `none` inside the monad.

[`CF.runBlock_eq` and `CF.run_eq`](../../../Silmaril/SSA/MLIRSSA/CF/Thms.lean)
lift equality of the entry and successor computations to equality of the
ordered runs for every fuel. This rule allows distinct body languages and
requires agreement of the entire computation in the same monad. Comparing
only returned scalar values would lose observable effects.

## Check

```sh
lake build --wfail +Silmaril.Calculi.MLIRSSA.Checks +Silmaril.SSA.MLIRSSA.CF.Thms
lake env leanchecker --fresh Silmaril.Calculi.MLIRSSA.Checks
lake env leanchecker --fresh Silmaril.SSA.MLIRSSA.CF.Thms
```
