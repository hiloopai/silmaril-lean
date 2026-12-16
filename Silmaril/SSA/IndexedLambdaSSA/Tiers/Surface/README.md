# Checking the written arity of LetSeq and LetCase

These are new Silmaril comparisons for the λSSA family of **Jad Ghalayini
and Neel Krishnaswami**. See [*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2),
[Ghalayini's thesis](../../../../../NOTICES/imbrem-thesis/README.md)
and the [notice for Neel Krishnaswami's *ssa-v2*](../../../../../NOTICES/KrishnaswamiSSA/README.md),
revision `80df7eaef18731316a51ccf036a32b6eb662b033` (`notes/lambda-iter-and-eec.md`).

Import `Silmaril.SSA.IndexedLambdaSSA.Tiers.Surface.Thms`.
Names below are relative to `Silmaril.SSA.IndexedLambdaSSA.Tiers`.

## Why check the spelling?

The [lower-tier API](../README.md) restricts the surface constructors
and checks typing on the binary expansion. A projection of field zero
from a declared triple expands to a projection from the outer pair.
It never inspects the remainder. Even an input of type `Unit × Unit`
passes that binary check. The [counterexample](Checks.lean) proves that
the declared triple cannot typecheck at **any** result type. A two-field
projection from the same input has the identical selected expansion.

Use `Seq.Checked` or `Case.Checked` to require the existing
[indexed typing judgment](../../Typing/Defs.lean) in addition to the
specified binary derivation. This judgment needs `TypeFormers τ` even in
LetSeq. The original LetSeq API needs only product and unit formers.
The check is a proposition about the surface judgment. It does not
choose a unique derivation or require that all binary derivations agree
on intermediate types.

## What remains equivalent

[embed_typed_iff, typed_lower and typed_quote](Typing.lean) hold in
both tier namespaces. The inclusion into LetIter reflects typing on
binary terms. Expansion of a well-typed spelling therefore has a
lower-tier witness, and any native witness has a typed quotation.

In [Seq.Checked and Case.Checked](Defs.lean), `exists_selection` covers
every independently typed spelling. `split` quotes each selected binary
endpoint. `forget` gives a **bijection on equation classes** and
`forget_equate` identifies it with dropping the extra surface proof on
representatives. The counterexample rules out surjectivity on raw spellings.

[algebraIso and relationalIso](Thms.lean) compose this change of
presentation with the existing binary comparisons. The map lemmas
identify the opcode action on checked spellings and selected derivations.
The reduct lemmas retain the entire native functors on models and
morphisms. The satisfaction lemmas reduce to the original tests on
operation algebras or successful outcomes of typed primitive relations.
The signature maps preserve primitive source, target and effect.
[Checks](Checks.lean) also illustrates `Signatures.compare` across profiles.

`Seq.Checked.toCase` and `Case.Checked.toIter` carry the same spelling
and embed its selected derivation. For regions use the
[typed region comparison](../Regions/README.md) and the
[singleton-exit translation](../Regions/Relational/README.md).

## Check

```sh
lake build --wfail +Silmaril.SSA.IndexedLambdaSSA.Tiers.Surface.Checks
lake env leanchecker --fresh Silmaril.SSA.IndexedLambdaSSA.Tiers.Surface.Checks
```
