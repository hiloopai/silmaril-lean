# Neel Krishnaswami’s SSA calculus over interpretations

**Neel Krishnaswami** wrote *ssa-v2* and these proofs. Silmaril publishes
them with his permission. The source revision is
`146c6de8f986ac823e6d6bff7aee3a5f86d5a283` (16 December 2026).
The [notice](../../../NOTICES/KrishnaswamiSSA/README.md) credits the original
pin `80df7eaef18731316a51ccf036a32b6eb662b033` and third-party work.
The [preceding release](krishnaswami-pool-laws.md) and its imports remain
available. Silmaril supplied the namespace, conversions and clients.

## Values without a machine

B3 moves the choice of the operation `flip : 1 → 1 + 1` into
[`SSA.Interpreted.Ref.Interpretation`](../../../Silmaril/SSA/KrishnaswamiSyntax/Ref/Model/Defs.lean).
The record also interprets the base types and pure operations, designates a
location type and maps names into it. The pure operations and the name map
are equivariant. The state algebra `W` is a parameter. To evaluate a value,
no step relation is required.

The [base client](../../../tests/ssa/krishnaswami/SyntaxBase.lean)
combines substitution with a permutation of the environment.

```lean
module

import Silmaril.SSA.KrishnaswamiSyntax.Ref.Thms

/-! Use Neel Krishnaswami's substitution and equivariance laws without choosing a machine. -/

namespace SSA.Interpreted.Ref

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

example (I : Interpretation 𝔸 S W) (π : FinPerm 𝔸) {Γ Δ : Ctx S} {A : S.Ty}
    (v : Tm S .pure Γ A) (σ : Subst Γ Δ) (δ : I.env Δ) :
    I.val (v.subst σ) (π • δ) = π • I.val v (I.substEnv σ δ) := by
  rw [I.val_smul, I.val_subst]

example (M : SSA.Ref.Structured.Model 𝔸 S W) : M.flat.interpreted.flat.structured = M := by
  rw [SSA.Ref.ModelD16.flat_interpreted, SSA.Ref.Structured.Model.structured_flat]

end SSA.Interpreted.Ref
```

## What still needs a model?

`Model` adds the machine and a step law for the designated flip.
Each injection is possible, with state unchanged and no fresh names.
This yields a scheduler. Syntax such as `RTm` is indexed by an
interpretation. Its model-dependent semantics uses `M.toInterpretation`
as the index, sometimes written `M♭` locally.

| Use | Entry point and hypotheses |
| --- | --- |
| [Base soundness](../../../Silmaril/SSA/KrishnaswamiSyntax/Ref/Sound/Thms.lean) | `Der.sound` takes machine equivariance and no invention, W1 and W2, validity of each operation specification with its freshness flag, and semantic validity of the axiom instances. |
| [Signature restriction](../../../Silmaril/SSA/KrishnaswamiSyntax/Sig/Restrict/Defs.lean) | `Model.restrict` takes a signature homomorphism and choices of flip and location whose images are the target model’s choices. |
| [Pure categorical semantics](../../../Silmaril/SSA/KrishnaswamiSyntax/Sig/ModelInterp/Thms.lean) | `Model.interpP_lift` identifies the value in the model with the interpretation of the lifted pure term. It takes an indexed Elgot Freyd category over types and an interpretation of the extended effects. |

## Existing models

The [conversions](../../../Silmaril/SSA/KrishnaswamiSyntax/Compatibility/Thms.lean)
regroup fields. Use `M.interpreted` for a `SSA.Ref.ModelD16` and
`M.flat.interpreted` for a `SSA.Ref.Structured.Model`. Both model
round trips are definitional equalities. An earlier interpretation
alone needs an explicit `f : S.Flip` for `I.designate f`.
The reverse map is `forgetFlip`. These conversions do not identify
inductive judgments indexed by the different records.

## Scope and build

The [base import](../../../Silmaril/SSA/KrishnaswamiSyntax/Ref/Thms.lean)
covers B3 in `lean/SSA/Generic/Calculus/Ref/` and
`lean/SSA/Generic/Calculus/Sig/` at `ef29b43c` through the revision above.
For an affected source module `Ref/X.lean`, use
`Silmaril.SSA.KrishnaswamiSyntax.Ref.X.Thms`. Likewise for `Sig`.
Unchanged dependencies retain their earlier identities.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiSyntax.Ref.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiSyntax.Ref.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/SyntaxBase.lean
```

## Concurrent syntax and the exchange clause

B3 also indexes `ThrModel I`, `CTm`, `CJudg`, `CDer`, `CDerOn` and
`SafeRel` by an interpretation. The
[generic import](../../../Silmaril/SSA/KrishnaswamiSyntax/Generic/Thms.lean)
provides the syntax and metatheory under `SSA.Interpreted.Ref`.
`ThrModel.parts` interprets the same signature over parts. The
[rule-set construction](../../../Silmaril/SSA/KrishnaswamiSyntax/Conc/MetaRules/Defs.lean)
checks the constructor names and order before reusing `SSA.Ref.CRuleD16`.
`cDer_iff_on` relates derivations to the subset calculus with every rule enabled.

B4a adds [`OpSpec` and `SafeRel.OpXAt`](../../../Silmaril/SSA/KrishnaswamiSyntax/Conc/SafetyOpX/Defs.lean)
in `lean/SSA/Generic/Calculus/Conc/SafetyOpX.lean`.
An operation specification has a ghost parameter, a nominal annotation
with a side condition, and equivariant assertions `pre`, `post`,
`take` and `put` on parts. In a given environment the clause requires

- the side condition and support of the continuation by the environment,
- for **every** result, inclusion of `F.wk ∗ take` in `put ∗ F'`,
- validity of the continuation from `post ∗ F'` at each result satisfying
  the conditional freshness test.

It concludes validity of the operation and continuation from `pre ∗ F`.
The rest `F'` may depend on the result. Freshness narrows the continuation
premise only. The exchange inclusion is unconditional on freshness.

For a state specification `sp`, `sp.lift T` uses the unit annotation,
a trivial side condition and empty resources for both transfer assertions.
[`R.opXAt_lift_iff sp fr`](../../../Silmaril/SSA/KrishnaswamiSyntax/Conc/SafetyOpX/Thms.lean)
proves `R.OpXAt (sp.lift T) fr ↔ R.OpAt sp fr` for **any** abstract
safety relation `R` and freshness proposition `fr`. In the forward
direction choose `F' = F.wk`. In the reverse direction the inclusion
reduces to `F.wk ⊆ F'`. The proof uses `ValidAt.mono` to restrict
the continuation’s precondition. The
[operation client](../../../tests/ssa/krishnaswami/SyntaxOp.lean)
uses the forward direction with `ValidReg.op` to type the continuation
semantically.

This specialization does not establish `OpXAt` for an arbitrary exchange
or add a CAS derivation rule. The [CAS protocols](krishnaswami-protocols.md)
and [heap-only observation proposal](krishnaswami-pool-laws.md#source-and-migration)
have separate scopes. At this pin, neither `Observable` nor `NoCell`
is a premise of `CDer.observe`.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiSyntax.Generic.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiSyntax.Generic.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/SyntaxOp.lean
```
