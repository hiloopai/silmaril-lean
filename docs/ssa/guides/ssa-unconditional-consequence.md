# Do all monads on Set validate the same unconditional SSA rewrites as all categorical models?

**No.** Deleting a redundant scan gives an equation valid in every
strong Elgot monad on Set. An indexed Elgot Freyd category on the
same Set base distinguishes the two open programs. The equation
has **zero premises** and uses **no effectful instructions**.
Iteration itself has impure grade.

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)
wrote *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
We use his sequential calculi, indexed Elgot laws, translations and
the factorial example's vocabulary. See `notes/lambda-iter-and-eec.md`
§3.2, `notes/proofs.md` §§1, 3, 5 and
`lean/SSA/{Cat/IndexedFreyd,Model/Rel,Iter/Sem,Trans/Denot}.lean`.
The rewrite, model with costs and separation proofs are new Silmaril
work. They leave the port and the example's signature unchanged.

## The rewrite

Let `scan(x)` start at x, return unit if `isZero` selects the left
tag and otherwise continue at `pred` of the current state.

```text
Slow                                 Fast
y ← x                                y ← x
loop                                 loop
  scan(x)
  if isZero(y) then return ()          if isZero(y) then return ()
  y ← pred(y)                          y ← pred(y)
```

The inner scan restarts at the **original** x on every outer visit,
including the final test. Its return is discarded. In
[Rescan.rewrite](../../../Silmaril/SSA/UnconditionalConsequence/Rewrite.lean)
both operands are native λ_iter computations with one free variable,
unit result and an identity signature link.

Both sides of [Rescan.separation](../../../Silmaril/SSA/UnconditionalConsequence/Separation.lean)
use the [existing factorial signature](../../../Silmaril/SSA/CalculiTranslations/Defs.lean).
Its only sort can be any object of `Type u` admitting the declared
instructions. Its four pure symbols are a two-tag test, an endomap,
a binary operation and a constant. **All** sort assignments and
interpretations of those symbols are quantified over. The last two
symbols are unused. There are no equations for the test or
predecessor. Only the countermodel chooses the natural numbers.
The comparison uses the same universe u for both computation homs
and pure maps, for every u.

## Why all monads validate deletion

[Scan.pointwise](../../../Silmaril/SSA/UnconditionalConsequence/Monadic.lean)
applies in **every** indexed Elgot Freyd background on Set. It allows
an arbitrary pure initial map and transition into a sum of exits
and continuing states. Fix one input and pull both computations
back along the corresponding map from the singleton.

* If the initial state has a finite exit, induction using fixpoint
  forces the inner scan to return the pure exit value at that input.
  The inner scan depends only on the initial input. Parameter
  naturality removes it from the entire outer body there.
* Otherwise the states with no finite exit form a subset closed
  under continuation. Uniformity restricts the pure scan to this
  subset. Moving a postcomputation to the exits has no effect there
  because every transition continues. Unfold the slow program once
  and apply this absorption law to its first scan.

No least-fixed-point or termination axiom is needed. Representable
computations are functions into a representing object. Equality after
every singleton pullback implies equality of those functions.
`Scan.represented` and `Rescan.monadic_valid` apply this argument.
[Scan.finite_ext](../../../Silmaril/SSA/UnconditionalConsequence/Finite.lean)
also gives extensionality for **any** background when the input
type is finite, by the initial-object and binary coproduct laws.
Thus `Rescan.of_finite` covers finite machine types without a
termination hypothesis.

## Why the categorical equation fails

A [costed relation](../../../Silmaril/SSA/UnconditionalConsequence/Defs.lean)
records triples of input, return and natural-number cost.
`Cost.Covers f g` requires each return of f at cost n to be possible
in g at some cost m with `m + 1 ≤ k * (n + 1)`. **One k** must work
for all inputs, results and runs. [Equality](../../../Silmaril/SSA/UnconditionalConsequence/Quotient.lean)
is mutual coverage. This compares the cheapest costs of matching
returns. A divergent path by itself contributes no return.

Pure computations cost zero. Sequencing adds costs. Each continuing
loop edge adds one. The [model](../../../Silmaril/SSA/UnconditionalConsequence/Model.lean)
satisfies every indexed Elgot law for arbitrary pure maps on Set.

* Unfolding a loop removes at most one unit, absorbed by a factor
  of two. Nesting and flattening charge exactly the same continuing
  edges. Moving a continuation to each exit preserves the sum.
* The cost of a finite run plus one is the sum of the body costs
  plus one per visit. A uniform multiplier for matching transitions
  therefore works unchanged for matching runs. This proves both
  well-defined iteration on the quotient and uniformity, even when
  the pure simulation is many-to-one.

In [Countdown.witness](../../../Silmaril/SSA/UnconditionalConsequence/Countdown.lean)
every input n exits. `fast_iff` gives cost n and `slow_iff` gives
cost `(n + 1)² − 1`. Input k refutes k as a proposed multiplier.
The two computations agree at **every singleton** but differ on the
full input type. `Countdown.improves` proves coverage in the
optimizing direction. `no_bound` refutes the reverse direction.

## Implications and scope

* [Transfer](../../../Silmaril/SSA/UnconditionalConsequence/Transfer.lean)
  gives `label_separation`, `lexical_separation`, `anf_separation`,
  `strict_separation` and `program_separation` on the same signature.
  The checked flat program carries a dominance derivation. These are
  equations of denotations, with no claim about a backend's timings.
* Validation in all monads alone cannot certify unconditional
  **equality** for arbitrary categorical targets. Here deletion
  improves cost and preserves the returned value. The choice of
  observations and of equality versus refinement matters.
* The [one-premise](ssa-finite-consequence.md) and
  [countable-premise](ssa-same-base-consequence.md) examples used
  `Orbit.signature`, whose tag-producing instruction is effectful.
  Repeating such an instruction can change the observable effects.
  This proof settles the general question using the original
  factorial signature. It leaves unconditional agreement specific
  to `Orbit.signature` open. The [ideal model](ssa-principal-consequence.md)
  of the one-premise example cannot supply an unconditional
  separator at **any** signature.

## Reproduce

```lean
module
import Silmaril.SSA.UnconditionalConsequence.Thms

open SSA.CalculiTranslations.Factorial
open Silmaril.SSA.UnconditionalConsequence Rescan

example : monadic.{0}.Entails ∅ rewrite ∧ ¬ categorical.{0}.Entails ∅ rewrite :=
  separation

example {K : SSA.IndexedElgotFreyd.{0} Type} (I : SSA.Interp signature K)
    [Finite (I.ty number)] : categorical.Sat ⟨K, I⟩ rewrite :=
  of_finite I
```

[Additional clients](../../../Silmaril/SSA/UnconditionalConsequence/Checks.lean)
check source, link, judgment, exact costs and erasure.

```sh
lake --wfail build +Silmaril.SSA.UnconditionalConsequence.Checks
make check CHECK_TARGETS=+Silmaril.SSA.UnconditionalConsequence.Checks
lake env leanchecker --fresh Silmaril.SSA.UnconditionalConsequence.Checks
```
