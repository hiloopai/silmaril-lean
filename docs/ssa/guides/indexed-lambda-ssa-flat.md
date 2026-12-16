# Indexed flat λSSA at a shared entry context

**Neel Krishnaswami** wrote *λ_SSA, ordinary SSA, and the label calculus*
(`notes/ssa.md`, §§1–2, revision `80df7eaef18731316a51ccf036a32b6eb662b033`).
See the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The native calculus follows **Jad Ghalayini and Neel Krishnaswami**,
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2),
especially Figures 8–10 and 14–20. See also
[Ghalayini's thesis notice](../../../NOTICES/imbrem-thesis/README.md).

This is a new Silmaril extension of Isotope's
[flat λSSA](../../../Silmaril/SSA/Isotope/LambdaSSA/Flat/Thms.lean) and its
[ordered entry institution](../../../Silmaril/SSA/Isotope/LambdaSSA/Semantics/ITree/Ordered/Flat/Entry/Institution/Thms.lean).
It leaves the pinned calculus unchanged. Krishnaswami's intrinsic
`lean/SSA/Ord/Syntax.lean` has a [separate indexed presentation](ssa-indexed-krishnaswami.md).

## Write a table

Import [`Silmaril.SSA.IndexedLambdaSSA.Flat.Thms`](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Thms.lean).
The names below are relative to `Silmaril.SSA.IndexedLambdaSSA`.
This client passes a captured value to block zero under the middle tag.
The block sends each payload to its own exit.

```lean
module

import Silmaril.SSA.IndexedLambdaSSA.Flat.Thms

open Silmaril Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA

private def three : Spelling .mixed 3 := .indexed (.inr rfl)

private def route (Φ : Type) : FiniteCFG .mixed Φ 1 3 1 where
  entry := .br 0 (.inj three 1 (.bv 0))
  block _ := .switch three (.bv 0) (fun i => .br (i.natAdd 1) (.bv 0))

example {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ] (A : Fin 3 → τ) :
    (route Φ).Typed (.snoc .nil (A 1)) (fun _ => sumTy A) A := by
  refine ⟨.br (.inj A (.var rfl)), fun _ => .switch A (.var rfl) (fun i => .br ?_)⟩
  rw [Isotope.SSA.FiniteSum.append_right]
  exact .var rfl
```

The [operands](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Operand/Defs.lean)
use bounded positional variables, primitive calls, lets, tuples, projections,
two-field splits, injections and matches. `Operand.Typed` checks the
written expression via `Expr.Typed`. `Operand.erase_expand` identifies
native positional LetCase erasure with [indexed expression](indexed-lambda-ssa.md)
expansion. `Operand.eval_get_tuple` retains the effects of every field in
increasing index order, even for a projection.

The [flat grammar](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Defs.lean)
has jumps, lets, splits and switches. Only `FiniteCFG` binds labels.
Internal blocks precede exits. Every block receives its own typed payload
above the same captured context. A switch binds the selected payload at
zero. A two-field split binds the second field at zero and the first at one.

| Arity | Product and sum types | Flat switch |
| --- | --- | --- |
| 0 | Unit and empty | Jump with an aborting operand |
| 1 | The sole component | Evaluate once and bind the payload with a let |
| 2 | Native product and coproduct | Native binary case |
| 3 or more | Right-associated, without a trailing unit or empty | Nested cases that skip each temporary below the payload |

`Profile.binary` allows arities zero and two. `unaryBinary` adds one.
`indexed` admits every finite arity. `mixed` also admits ordinary zero
and two. Each field or alternative may have its own type. For named
indices choose an enumeration `Fin k ≃ I`. See
[ordered products and coproducts](ssa-indexed-products.md) for regrouping
and permutations of computed values. No quotient here commutes primitive
calls or identifies arbitrary changes of bracketing. The native encoding
used to pack the exits retains its own empty tail.

## Empty switches and recursion

`Flat.native_labels` proves that a binary flat tree must have a jump
target. The [tree dispatcher](../../../Silmaril/SSA/IndexedLambdaSSA/Defs.lean)
can introduce a nested CFG at arity zero. A flat switch instead evaluates
`abort` on the scrutinee in the operand of a jump. At every positive
arity `Flat.erase_dispatch` proves literal equality with the tree dispatcher.

The [entry translation](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Entry/Defs.lean)
chooses label zero when a block or exit exists. When **both counts are
zero**, it adds one unit-typed private block that jumps to itself. There
are still no external exits. `Flat.Entry.Table.blocks_expand` states the
exact count. `FiniteCFG.pad_unreachable` rules out even a finite jump from
the entry to that block. An empty switch still evaluates its scrutinee.
The absence of a finite jump alone says nothing about its effects, faults
or divergence.

The [independent operational rules](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Semantics/Defs.lean)
use `Flat.Step` for one jump and `FiniteCFG.Path` for a finite sequence
of internal jumps followed by an exit. `Flat.step_iff` allows arbitrary
label relocation. `FiniteCFG.eval_iff` and `Flat.Entry.Table.eval_iff`
preserve and reflect the exit, value and state of the expanded graph before
packing. They work for nondeterministic primitives. `FiniteCFG.target_independent`
compares **finite results** for any two choices of the abort target.

[Simultaneous substitution](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Substitution/Thms.lean)
preserves spelling and lifts the images under arm and block binders.
`Operand.expand_subst` commutes with native positional substitution.
`FiniteCFG.expand_subst` and `pad_subst` commute with substitution on
the erased graph. Use `Operand.related` for the canonical extension of a
finite substitution to natural indices. `FiniteCFG.Typed.subst` requires
typed images. `FiniteCFG.eval_subst` compares finite outcomes
under an extension whose images return exactly the specified values with
unchanged state at every index and initial state. It gives no permission
to duplicate arbitrary effectful computations.

## Which institutions are equivalent?

Fix the sorts, their interpretation `AtomValues`, the event family and
the ordered entry context. A sentence compares two typed tables with a
common exit family. Each side may choose its own internal count and
parameter types.

* [`Flat.Entry.toNative`, `coInsIso` and `compare`](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Entry/Thms.lean)
  use the native primitive signature category. A map preserves the expanded
  source and target types. Its Boolean effect map fixes bottom and carries
  each instruction's effect to the new effect. It can identify opcodes.
* `Sentence.expand_quote` recovers the entire native sentence.
  `Sentence.cls_eq_iff` equates written sentences precisely when their
  expanded sentences are equal, including the block types and code.
  `Sentence.quote_expand` is the inverse on these classes. At arity two
  different mixed spellings can expand identically. A label-free table
  acquires a block on quotation after expansion. Thus the round trip from
  written syntax is an identity only after taking classes.
* `map_cls` identifies signature change with structural relabelling of the
  written programs. `models` and `reduct` give equality of model functors
  including their action on arrows. The native category is **discrete** on
  compatible typed and erased primitive interpreters. Model morphisms
  therefore witness equality. The reduct restricts both interpreters.
* `sat_trace_iff` tests the native weak interaction-tree trace order on
  packed programs at every typed input. `satisfaction` proves the reduct
  law for written comparisons. This ordered semantics uses native expansion.
  The independent path adequacy theorem above concerns finite outcomes.
* [`Flat.Signatures.equivalence`, `toNative` and `compare`](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Signatures.lean)
  also allow written `Shape` trees for primitive endpoints. Arrows are all
  native arrows between expansions. `roundTrip` and `nativeRoundTrip`
  identify the sentence and model actions along the signature unit and
  inverse counit. The result does not require literal preservation of
  endpoint spelling. There is no change of entry context along these arrows.

`Flat.Entry.packing` composes the comparison with native packing. No
inverse for packing, comparison with unrestricted nested CFGs or concrete
MLIR equivalence follows from the flat presentation isomorphism.

## Check the public API

```sh
lake build --wfail +Silmaril.SSA.IndexedLambdaSSA.Flat.Thms +Silmaril.SSA.IndexedLambdaSSA.Flat.Checks
lake env leanchecker --fresh Silmaril.SSA.IndexedLambdaSSA.Flat.Thms
lake env leanchecker --fresh Silmaril.SSA.IndexedLambdaSSA.Flat.Checks
```

[Checks](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Checks.lean) exercises
heterogeneous routing, captures under hidden binders, ordered effects,
empty labels, unary and mixed spellings, and an opcode map that changes
effects and identifies two primitives.
