# Transporting annotated judgments between logic signatures

**Neel Krishnaswami** proposed X1 in *ssa-v2*, concurrent
`theorems.md` §6.6 and `model.md` §5.14. See the [credits](../../../NOTICES/KrishnaswamiSSA/README.md).
These are new Silmaril proofs on the [guarded calculus](krishnaswami-stage-ops.md)
at `e12336bd2bf1086fc0c25a4b0fdf748215ba19a5`.

## What can change?

Keep the erased signature, designations, interpretation and thread
model fixed. Change the annotated operation family, the grade carrier
and its operations, and the table of region axioms. Supply a
[`LogicMap`](../../../Silmaril/SSA/AnnotatedTransport/Logic/Defs.lean)
for the chosen rule set. [`LogicMap.transport`](../../../Silmaril/SSA/AnnotatedTransport/Logic/Thms.lean)
transports every guarded derivation with **the same rules**, mode and
equation flag. A region of grade `ε` gets exactly the image grade.
The terms, assertions and label types are unchanged. This also covers
typings inside laws and equations inside typings.

## Which permissions matter?

| Enabled source rule | Requirement at a call |
| --- | --- |
| `op`, `opFresh` | Target contract fits the input and continuation. Use `R false .conseq` for a strict entailment. |
| `congOp`, `congOpFresh` at flag `b` | Same contract test using `R b .eqConseq`. No grade comparison. |
| `op`, `opFresh` | Target action followed by the translated continuation has the requested composite grade, or is below it at the original input with `R false .subEffectReg`. |

Exact agreements need no permissions. Disabled operation rules create
no matching obligations. [`Call` and `Fits`](../../../Silmaril/SSA/AnnotatedTransport/Calls/Defs.lean)
use the actual annotation, ghost argument, side condition, frame,
exchange remainder and freshness premise. A matching target may use
different witnesses. The source input must entail the target input.
The target continuation assertion must entail the source one.

With a common frame and remainder, [`Call.fits_of`](../../../Silmaril/SSA/AnnotatedTransport/Calls/Thms.lean)
reduces this to tests on the two specifications. In addition to the
precondition and postcondition directions above, require
`take_target ⊢ take_source` and `put_source ⊢ put_target`.
These carry the exchange through the unchanged frame. Supply the
target side condition and freshness when used. `GradeFits.seq`
discharges the composite bound using a bound on the generator.

## Limits of X1

The [read counterexample](comparisons/action-grade-bound.md) shows
why bounds alone cannot cover arbitrary rule sets. The table gives
sufficient local conditions. Other derivations may reach the same
judgment without these permissions.

`Grades` preserves order, predicates in the forward direction, unit,
sequencing, branching, parallel composition, weakening and the
observation and thread generators. The proof uses neither iteration
nor arbitrary grade substitution. The axiom inclusion is needed only
when `law` is enabled. If the rule set includes `lam`, `app`,
`thenReg`, `thenLab` or `roInv`, the map must also preserve the
exact predicate summary `fx`. Label types record that summary and
application compares against it. This equality is stronger than
the forward predicate implication in §5.14. The proof makes no
necessity claim about it. The partial read-only guard on the added
assertion is unchanged.

This theorem concerns derivability. It proves no validity of new
contracts and implements no renaming of base sorts or instructions.
For the image of a term under a signature homomorphism, see
[derivability across erased and annotated signatures](signature-transport.md).

## Public client

```lean
module
import Silmaril.SSA.AnnotatedTransport.Thms

#check SSA.AnnotatedTransport.LogicMap.transport
#check SSA.AnnotatedTransport.Call.fits_of
#check SSA.AnnotatedTransport.GradeFits.seq
```

The [client](../../../tests/ssa/annotated-transport/Client.lean) adds
freshness promises while changing action grades and applies the
existing read counterexample to the new certificate.

```sh
lake build --wfail +Silmaril.SSA.AnnotatedTransport.Thms +Silmaril.SSA.ActionTransport.Read.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/annotated-transport/Client.lean
lake env lean -DwarningAsError=true tests/ssa/annotated-transport/Audit.lean
lake env leanchecker --fresh Silmaril.SSA.AnnotatedTransport.Thms
make check CHECK_TARGETS=+Silmaril.SSA.AnnotatedTransport.Thms
node tests/ssa/krishnaswami/check_docs.cjs
```
