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
