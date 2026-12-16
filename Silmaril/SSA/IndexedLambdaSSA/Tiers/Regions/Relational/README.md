# Successful returns of typed nested λSSA regions

The calculus is due to **Jad Ghalayini and Neel Krishnaswami**.
See [*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2)
and the notices for [Ghalayini's thesis](../../../../../../NOTICES/imbrem-thesis/README.md)
and [Neel Krishnaswami's *ssa-v2*](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
revision `80df7eaef18731316a51ccf036a32b6eb662b033` (`notes/ssa.md`).
The finite-path institution and the singleton-exit comparisons here are
new Silmaril proofs and constructions for Isotope's nested calculus.

Import `Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Relational.Thms`.
Names below are relative to `Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions`.

## A model that follows jumps

[Relational.returns](Defs.lean) takes a model, a binary region with its
specified typing derivation, an input environment and a proposed output.
The output pairs the exit label with a value of that exit's type.
The predicate holds if there is a finite path to this output.

Operands use the native LetCase relation at the **selected** derivation.
A CFG can return directly from its entry or jump to an internal block.
`Relational.route` is a bijection from external returns and internal
transfers to the ordered labels of the combined context. Each transfer
extends the saved CFG input with the new block's argument. Native
`Relation.Iterates` collects the finite successful paths. An inner CFG
can return to a label local to its enclosing CFG.

The value family `D` needs product, unit and coproduct interpretations.
Primitives may be arbitrary typed relations. The signature records effects
and all maps preserve them. There is no purity condition. Aborts contribute
no output. This test does not distinguish failure from divergence, record
traces, or assert adequacy for the separate untyped operational semantics.

## Comparisons and limits

| API in [Relational](Institution.lean) | Guarantee |
| --- | --- |
| `iso`, `compare`, `map_equate` | Room isomorphism over typed primitive signatures and comparison across binary, unary/binary, indexed and mixed profiles. Relabelling acts on the specified derivations. |
| `returns_reduct`, `model_reduct`, `sat` | Relabelling and restricting the model give the same outcomes. The reduct on primitive relations and inclusions is the native LetCase functor. Satisfaction compares outcomes in every input environment. |
| `returns_mono` | Primitive inclusions preserve each individual successful outcome. Adding new outcomes can destroy an equation. |
| `loop_zero`, `loop_no_return`, `sat_no_exits` | A CFG without blocks uses only its entry. If no block or entry can exit, no finite return is possible. With zero exits every equation passes this test. |
| `sat_of_initial`, `sat_deadBlock` | Agreement in the initial structural model suffices. The converse fails because altering an unused block's type leaves all returns unchanged. |

The [selected presentation](../README.md) identifies precisely the
spellings with identical binary code **and derivation**. The isomorphism
compares this quotient with the new binary test. It leaves the other
region institutions and Krishnaswami's port unchanged.

## From LetCase to regions

[SingleExit.ret](Return.lean) jumps to exit zero with the exact positional
LetCase operand. The free context is empty, and bound contexts and result
types vary. [SingleExit.structural and SingleExit.relational](Thms.lean)
are natural transformations from the corresponding [LetCase institutions](../../README.md).
They preserve and reflect satisfaction and act by the identity on each
model category. `SingleExit.quote` chooses a canonical region spelling
in the target profile. The source's binary witness is preserved even
when the original spelling differs. This is a translation into single
jumps and makes no surjectivity claim for arbitrary CFGs.

## Check

[Checks](Checks.lean) follows a pair through two nested CFGs, rules out a
return from a self-loop, and separates two opcodes by extending a model.
A three-way indexed switch returns a binary pair from an outer variable.
Another example rejects a signature map that would change an effect.

```sh
lake build --wfail +Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Relational.Checks
lake env leanchecker --fresh Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Relational.Checks
```
