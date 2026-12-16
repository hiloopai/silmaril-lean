# S7 and the written replacement premises

Appendix to [base S7](base-s7.md). **Neel Krishnaswami** wrote *ssa-v2*.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) for revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The following proofs correct
one direction of the independence claim in base §6.1.

Section 4.1 asks for partial typings at **some** effects. Section 4.10
also explicitly types the continuation `r` on the existential producer
postcondition `X` separated from the frame `F`. The pinned
[`Der.replace`](../../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean)
takes the two whole-region typings instead of that separate premise.
Dropping the printed premise would change the question.

| Endpoint | New [theorems](../../../../../Silmaril/SSA/ReplaceEndpoints/Thms.lean) |
| --- | --- |
| Implementation | **Redundant.** `implementation` uses the producer and caller proofs alone, for any model, contracts, effect algebra and `X`. `compose` retains the mode and sequences the producer grade with any outer grade covered by the caller predicates. `from_statement` supplies the missing premise to the original constructor. |
| Specification | `one` and `vector` derive the typing with arbitrary heap contracts and standard effects when the caller proof omits replacement. `one_noInv` and `vector_noInv` allow replacement when it omits read-only invariance. The producer proof is unrestricted. |

Frame the producer and append an effect at the exit. Even when the
caller grade mentions its parameter, the outer inhale grade demands
none of the three predicates. Narrow the stoup and cut against the
caller lambda. The implementation syntax gains **no** inhale.

The specification inserts a unit and fresh location binders *below*
the caller argument. The vector proof reconstructs the existential
witness at each step, including pairwise distinctness. No producer is
retyped at a stronger freshness contract. Once both sides type, the
one-name equation transfers the composed grade by `eqEffectReg`.
The [counterexample for general contracts](replace-failure.md) uses both
nested replacement and read-only invariance in the caller.

[Public clients](../../../../../Silmaril/SSA/ReplaceEndpoints/Examples.lean)
use only the public theorem header.

```sh
root=Silmaril.SSA.ReplaceEndpoints.Examples
lake build --wfail "+$root"
make check CHECK_TARGETS="+$root"
lake env leanchecker --fresh "$root"
```
