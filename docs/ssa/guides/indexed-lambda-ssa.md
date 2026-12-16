# Indexed λSSA and LetIter

**Neel Krishnaswami** wrote *λ_SSA, ordinary SSA, and the label calculus*
(`notes/ssa.md`, §1) and *λ_iter, EEC with iteration, and the label calculus*
(`notes/lambda-iter-and-eec.md`, §1). The source revision is
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[source notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The binary syntax and semantics follow **Jad Ghalayini and Neel Krishnaswami**,
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2),
especially Figures 8–10 and 14–20. See also the
[notice for Ghalayini’s thesis](../../../NOTICES/imbrem-thesis/README.md).

This is new Silmaril work on the existing [Isotope calculi](../../projects/logic/lambda-iter-family.md).
It changes no source proof or equation. The corresponding intrinsic source
calculi in `lean/SSA/Lex/Syntax.lean` and `lean/SSA/Iter/Syntax.lean` have
different binders and typing interfaces. Their
[indexed development](ssa-indexed-krishnaswami.md) is separate.

Import [`Silmaril.SSA.IndexedLambdaSSA.Thms`](../../../Silmaril/SSA/IndexedLambdaSSA/Thms.lean).
The names below are in `Silmaril.SSA.IndexedLambdaSSA`.

## Programs and binders

[The syntax](../../../Silmaril/SSA/IndexedLambdaSSA/Defs.lean) has three families.
`Expr` covers λSSA expressions. `Region` includes multiple exits, nested CFGs,
recursive labels and captured variables. `Iter` covers positional and named
LetIter terms, including the state binder of iteration. All three use
[`IndexedProducts.Profile` and `Spelling`](ssa-indexed-products.md).

| Profile | Available arities and spellings |
| --- | --- |
| `binary` | Ordinary nullary and binary |
| `unaryBinary` | Ordinary nullary, unary and binary |
| `indexed` | Finite ordered families only |
| `mixed` | Ordinary nullary and binary alongside all indexed forms |

A field or alternative is a `Fin k`. For names in `I`, fix an enumeration
`e : Fin k ≃ I`, supply the family `a ∘ e` and use `e.symm name` to select.
The independent [typing rules](../../../Silmaril/SSA/IndexedLambdaSSA/Typing/Defs.lean)
take a family `A : Fin k → τ`. Each argument or arm can have a different
type. All arms share a result type or an exit list.

`prodTy` and `sumTy` expand to unit and empty at arity zero, to the
component itself at one, and to the native binary constructor at two.
Larger arities associate to the right without a trailing unit or empty.
For three alternatives the tags are left, right-left and right-right.
The native CFG exit encoding has a trailing empty summand. It remains
unchanged.

* `tuple`, `get`, `inj` and `matchSum` work at every admissible arity.
  `get` and `inj` require an index, so neither exists at zero.
  `split` retains the two-binder eliminator at arity two. Index zero
  refers to the second field. To use several projections of an effectful
  producer, bind its result once with `let₁`.
* Singleton dispatch binds the payload once. A nested right branch inserts
  a temporary below the payload. Arm index zero still names the payload
  and the other variables refer to the original environment.
* Empty expression dispatch aborts. For regions it aborts into a private
  label whose block is unreachable. This works even with no external exits.

`expand_quote` is literal equality for every native program.
`Typed.expand` and `typed_quote` preserve the specified typing judgment.
`expand_rename`, `expand_subst` and `expand_mapInstr` commute with the
native operations, including under recursive blocks and iteration.
The corresponding `Typed` lemmas preserve surface typing.
`Region.lsubst` and `Iter.fsubst` apply the native operation and quote
the result, which can change surface spelling.

## Evaluation and layouts

[Operational evaluation](../../../Silmaril/SSA/IndexedLambdaSSA/Semantics/Thms.lean)
executes the expansion. The finite-result theorems give independent
characterizations using the primitive transition relation.

* `eval_tuple` threads the state from field zero to the last field via
  `Sequence`. `eval_get_tuple` retains every field's effects.
* `variant_injective` separates tags and payloads, even for repeated types.
  `eval_match` characterizes exactly which arm runs. `eval_match_inj`
  executes the payload computation followed by that arm.
* [`eval_subst`](../../../Silmaril/SSA/IndexedLambdaSSA/Semantics/Substitution.lean)
  compares substitution with an environment when each image has exactly
  the specified state-preserving finite outcome. This does not justify
  duplicating effectful expressions or excluding additional faults or divergence.

[`permuteProd`, `permuteSum`, `flattenProd` and `flattenSum`](../../../Silmaril/SSA/IndexedLambdaSSA/Layout/Thms.lean)
transport already computed values. Each operation has a typing theorem and a
finite-result theorem preserving the final state. For flattening, supply
`(Σ i, Fin (size i)) ≃ Fin l`. Use `finSigmaFinEquiv` for row-major
order, including empty rows. The [value equivalences](ssa-indexed-products.md)
also give inverse grouping. No equation identifies arbitrary bracketings
or permits commuting primitive calls.

## Institution equivalences

There are two distinct quotients.

1. **Identical expansion.** `presentation` and the typed splits use
   `IndexedProducts.Split.equiv`. Expanding after quoting returns the
   original binary program. Quoting after expanding returns the original
   class. Different raw spellings can be in the same class.
2. **Observational equivalence.** Two programs agree when they have the
   same returns, faults and divergences in every native operational model,
   at the indicated value and state universes. This coarser quotient is
   needed to invert the compiler between LetIter and single-exit λSSA.

| Entry point | Sentences, models and signature change |
| --- | --- |
| [`Institution.regionIso`, `iterIso`](../../../Silmaril/SSA/IndexedLambdaSSA/Institution/Defs.lean) | Exactly typed equations in the native coherent categorical models for a fixed strong Elgot Freyd functor with central unit. `orderedRegionIso` and `orderedIterIso` use the native ordered models and inequalities. |
| [`Institution.Exact.algebraIso`, `relationalIso`](../../../Silmaril/SSA/IndexedLambdaSSA/Institution/Exact.lean) | LetIter with a free context. The quotient key retains the native typing **derivation**. All algebra homomorphisms or relation inclusions and their reducts are retained. |
| [`Signatures.regionCompare`, `iterCompare`](../../../Silmaril/SSA/IndexedLambdaSSA/Institution/Signatures.lean) | Raw simple-type profiles on opcodes. The signature category uses all effect-preserving maps between expanded endpoints over fixed base sorts. Arrows can identify opcodes. |
| [`Observations.regionsIso`, `termsIso`](../../../Silmaril/SSA/IndexedLambdaSSA/Institution/Observations.lean) | Equations and refinements of scoped programs modulo identical expansion, over discrete scopes and arbitrary primitive relations. Any fixed number of exits is allowed. |
| `Observations.singleExitIso` | Observational classes. Composes the existing `iterSSAIso` with the two profile comparisons. |

On normalized signatures the natural room isomorphisms have inverse sentence
functions and identity model functors. `Institution.reduct` and
`satisfaction` identify the existing model action and satisfaction test.
The [map lemmas](../../../Silmaril/SSA/IndexedLambdaSSA/Institution/Thms.lean)
show that signature change acts by structural relabelling on representatives.
`IndexedProducts.coInsIso` packages the natural isomorphisms in coINS.

For raw signatures `Signatures.equivalence` supplies the expansion and
quotation functors. Apply `IndexedProducts.reverseIso`, `forward_reverse`
and `reverse_forward` to the comparison to compute both sentence and model
round trips along the signature unit and inverse counit. These claims do not
cover arrows required to preserve unexpanded spelling. For typed
multi-exit compilation, `Institution.encode` transports the existing
comorphism with its diagonal-centrality hypothesis. It has no claimed inverse.

## MLIR region view and translation validation

[`SCF.lowerIso`, `iterIso` and `ssaIso`](../../../Silmaril/SSA/IndexedLambdaSSA/SCF/Thms.lean)
compare observational classes of the library's `RegionLoop` view of
`scf.while` with positional LetIter and single-exit λSSA.
The source has its own test, yield, exit, fault and divergence rules.
`SCF.wrap` runs a term in the initializer and exits immediately.
`wrap_observe`, `lower_wrap` and `wrap_lower` prove the two directions.
This inverse relies on the view allowing **arbitrary LetIter programs** inside
its regions. The signature category here is discrete scopes. These results
do not give an inverse for a concrete MLIR dialect, a parser, or unrestricted
multi-exit control flow. See the separate [pure MLIR comparison](mlir-ssa.md).

[The executable checks](../../../Silmaril/SSA/IndexedLambdaSSA/SCF/Validation.lean)
require decidable opcode equality.

* `SCF.validateIter` compares a candidate expansion with `RegionLoop.lower`.
* `SCF.validateRegion` compares the native LetIter encodings of a scoped
  candidate and `RegionLoop.compile`. Both regions must have one exit.
* `validateIter_sound` and `validateRegion_sound` give equality of
  observations at every model on acceptance. The region adds exit zero to
  each return. Both checks accept quoted reference code. Rejection is
  inconclusive for semantic equivalence.

## Checking the development

For example, this client uses the public header to recover a binary instruction
signature, including all its effect assignments, after quotation in any profile.

```lean
module

import Silmaril.SSA.IndexedLambdaSSA.Thms

open Silmaril Silmaril.SSA.IndexedLambdaSSA

example (p : Profile) (α ε : Type) (S : Silmaril.Isotope.Institution.InstrSig (Ty α) ε) :
    (Signatures.split p α ε).expand ((Signatures.split p α ε).quote S) = S :=
  (Signatures.split p α ε).expand_quote S
```

Run each fresh replay separately from the repository root.

```sh
lake build --wfail +Silmaril.SSA.IndexedLambdaSSA.Thms +Silmaril.SSA.IndexedLambdaSSA.Checks
lake env leanchecker --fresh Silmaril.SSA.IndexedLambdaSSA.Thms
lake env leanchecker --fresh Silmaril.SSA.IndexedLambdaSSA.Checks
```

[Checks](../../../Silmaril/SSA/IndexedLambdaSSA/Checks.lean) imports the whole
header. It tests the signature round trip, arities zero through three,
heterogeneous tags, capture avoidance, swapped effects and both outcomes
of the validators.

Fresh replay also loads the proof of LetIter's
[`repairedProjection_packedNative_eq_iff`](../../../Silmaril/SSA/Isotope/LetIter/Categorical/Syntactic/AbortSequence/Category/Reflection/Thms.lean).
The reflection proof and the packing header used to declare anonymous local
instances in the same namespace. Local registration still gave each definition
a name, so `instTypeFormers` and `instHasTy` each had two owners.
The reflection proof now registers the existing `Bridge.thesisTypeFormers`
and `Bridge.thesisHasTy` locally. This Silmaril correction leaves the
theorem's hypotheses and Neel Krishnaswami's pinned development unchanged.
