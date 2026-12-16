# Conservativity for standalone lexical expressions

**Neel Krishnaswami**, *λ_SSA, ordinary SSA, and the label calculus*,
`notes/ssa.md` §§2.1, 2.7 and §5 point 3, *ssa-v2* at
`80df7eaef18731316a51ccf036a32b6eb662b033` ([notice][notice]).
Krishnaswami proves the forward inclusion (E3) and raises the
converse. The [region proof](ssa-lexical-reflection.md) concludes in
the region judgment. Here the conclusion uses only the expression
rules of Figures 14–16 of **Jad Ghalayini and Neel Krishnaswami**,
[*The Denotational Semantics of SSA*, v2](https://arxiv.org/abs/2411.09347v2),
under §2.1's two-effect, all-value-variable restriction.

**Iteration adds no equations between loop-free expressions.** On
pure expressions, effectful instructions add no equations either.
The new Silmaril [proof and API][api] work for arbitrary signatures,
contexts and result types. No inhabitedness assumption is needed.

| Result in `SSA.ExpressionReflection` | Statement |
|---|---|
| `reflect`, `fragment_iff` | `ExprEq F a b` is equivalent to both endpoints fitting `F` and `SSA.Eqv a b`. The λ_iter derivation may use arbitrary intermediate terms. |
| `paper_iff`, `value_iff` | Standalone equality of loop-free computations reflects to `.paper`. Equality of lifted pure terms reflects all the way to `ValueEq`. |
| `lab_iff` | The same criterion uses λ_lab equality after Krishnaswami's continuation translation with a single return arrow. |
| `models_iff`, [`separate`][separate] | At either loop-free bound, equality is exactly agreement in all the action-tree interpretations below. Inequality gives a model and input with different trees. |

The proof leaves [`ExprEq`][rules] unchanged. Its six iteration
constructors require `F = .iter`, so none can occur in a proof
at `.paper` or `.value`. This is an existence proof using classical
choice. It gives no decision procedure or expansion bound and makes
no claim that action trees are complete for arbitrary looping terms.

## Separating interpretations

* [`possible_iff_separate`][consistency] characterizes when λ_iter
  distinguishes the two injections of unit. They coincide exactly
  when the input context admits a pure term of empty type. In this
  case `LexEquations.ExprEq.initial_of_pure` already equates every
  pair admitted by the chosen expression fragment.
* [`exists_support`][support] extends a possible context to a maximal
  consistent collection of types. If neither summand can be added,
  each gives a pure contradiction using finitely many assumptions.
  Case analysis then refutes the sum. This gives the disjunction law
  for inhabitation even for infinite signatures.
* [`realize`][model] extends any functional collection of recorded
  pure calls on constructor values to a total interpretation. Atomic
  variables get distinct names. An unrecorded input has an available
  output by the pure instruction's typing. Effectful calls instead
  produce action nodes carrying the symbol and argument, with a
  continuation for every reply, including the case of no replies.
* [`focus`][focus] puts any loop-free computation in evaluation
  order at its original bound. Instructions have variable operands.
  The continuation of a sum test is distributed into both branches.

## Testing open expressions

[`constructor_tests`][inputs] reduces equality at *any* of the three
fragment bounds to testing all constructor substitutions. Unlike closing
the terms, this permits fresh variables at atomic leaves. It works for
arbitrary base types and instructions.

An [observer][observer] is a predicate on computations of one answer
type, invariant under derivable equations. Two pure values agree for
the observer if replacing one by the other in **any** continuation at
that bound preserves the predicate. This relation records information
local to a path. It adds no equation to the expression theory.

* [`select_data`][select] keeps a distinction while assigning a
  constructor value to a pure expression. Product projections suffice
  for pairs. Sum η ensures at least one branch preserves the distinction.
  A new atomic name can be introduced by binding the value.
* [`select_inputs`][inputs] applies this construction to the whole
  context. `agrees_subst` turns pointwise agreement into simultaneous
  replacement.
* [`answer` and `reply`][calls] handle repeated pure calls and
  matching effectful calls respectively. Every model of the extended
  table realizes the old entries by `restrict_names`.

## From a distinction to unequal trees

[`focus_separates`][separate] compares two finite computations by
induction. Constructors, tests and pure calls reduce on either side,
preserving the distinction. At a pair of returns an injective naming
separates distinct values. A return differs from a call. For two calls,
equality of nodes forces the same symbol and argument. Their
continuations must then agree at every reply. The constructor reply
chosen above contradicts this by induction. See the [evaluation
equations][eval] for the connection to Krishnaswami's `Interp.interp`.

[`complete`][separate] starts with an empty table and the predicate of
being provably equal to the first term. It follows that agreement in
all these models forces a derivation in the original fragment.
Krishnaswami's soundness theorem supplies that agreement from any
λ_iter equation, including proofs using iteration uniformity.

## Public client

```lean
import Silmaril.SSA.ExpressionReflection.Thms
open SSA SSA.LexEquations SSA.ExpressionReflection

example {S : Sig} {Γ : Ctx S} {A : S.Ty} {a b : Tm S .imp Γ A}
    (ha : Fragment.paper.fits a) (hb : Fragment.paper.fits b) (h : Eqv a b) :
    ExprEq .paper a b :=
  (paper_iff ha hb).mpr h

example {S : Sig} {Γ : Ctx S} {A : S.Ty} {v w : Tm S .pure Γ A}
    (h : Eqv v.up w.up) : ValueEq v w :=
  value_iff.mpr h
```

[Examples][examples] use a pure instruction whose target is empty.
The context with an operand is impossible, but the empty context is
possible. An effectful instruction returning that operand type can
still be interpreted. `calls_distinct` separates two effectful calls
with no replies by [`first_call`][separate]. `outside_paper` shows
why the endpoint restriction matters even for a terminating loop.

```bash
lake build --wfail +Silmaril.SSA.ExpressionReflection.Examples
find Silmaril/{,Proofs/}SSA/ExpressionReflection -name '*.lean' |
  sed 's/\.lean$//;s|/|.|g' |
  lake env xargs -I@ env SILMARIL_REPLAY_MODULE=@ lean tools/compiler-explorer/Replay.lean
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/ExpressionReflection/Thms.lean
[consistency]: ../../../Silmaril/SSA/ExpressionReflection/Consistency/Thms.lean
[support]: ../../../Silmaril/SSA/ExpressionReflection/Inhabitation/Thms.lean
[model]: ../../../Silmaril/SSA/ExpressionReflection/Model/Thms.lean
[focus]: ../../../Silmaril/SSA/ExpressionReflection/Focus/Thms.lean
[examples]: ../../../Silmaril/SSA/ExpressionReflection/Examples.lean
[inputs]: ../../../Silmaril/SSA/ExpressionReflection/Inputs/Thms.lean
[observer]: ../../../Silmaril/SSA/ExpressionReflection/Observation/Defs.lean
[select]: ../../../Silmaril/SSA/ExpressionReflection/Selection/Thms.lean
[calls]: ../../../Silmaril/SSA/ExpressionReflection/Calls/Thms.lean
[eval]: ../../../Silmaril/SSA/ExpressionReflection/Evaluation/Thms.lean
[separate]: ../../../Silmaril/SSA/ExpressionReflection/Separation/Thms.lean
[rules]: ../../../Silmaril/SSA/LexEquations/Expression/Defs.lean
