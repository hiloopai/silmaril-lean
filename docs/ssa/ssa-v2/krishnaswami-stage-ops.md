# Neel Krishnaswami’s partial read-only rule and atomic exchange

**Neel Krishnaswami** wrote *ssa-v2* and its proofs. Silmaril publishes them
with his permission. This release covers eight commits after
[operation specifications](krishnaswami-op-specs.md), through
`e12336bd2bf1086fc0c25a4b0fdf748215ba19a5`. See the
[notice](../../../NOTICES/KrishnaswamiSSA/README.md) for the original
`80df7eaef18731316a51ccf036a32b6eb662b033` pin and third-party credits.

## Which derivations transfer?

The terms, judgments, rule names and operation families keep their identities.
[Decision 69](comparisons/partial-locksets.md) changes one typing rule.
`SSA.Lockset.Ref.CDer.roInv` requires `μ = .part → F'.LocksetFree`
for the assertion conjoined with the precondition and the postcondition.
It imposes no such condition on the separating frame `F` or in total mode.

[Lockset independence](../../../Silmaril/SSA/KrishnaswamiStageOps/Conc/Model/Thms.lean)
means that resetting the lockset of an obligation token preserves membership
at each environment. Formulas, heap assertions, handles, lock cells and
`obsAny` have this property. An exact `obsA` fails if the context has
an environment. Here is a composite invariant.

```lean
module
import Silmaril.SSA.KrishnaswamiStageOps.Generic.Thms

namespace SSA.Designated.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig}
    {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W]
    {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {Γ : Ctx S}
    {B : S.Ty} (Q : FmlIn T (B :: Γ)) :
    CAssn.LocksetFree ((Q.assn.star (obsAny T (B :: Γ))).ex) :=
  ((CAssn.LocksetFree.assn Q).star CAssn.LocksetFree.obsAny).ex

end SSA.Designated.Ref
```

Silmaril’s [transport theorems](../../../Silmaril/SSA/KrishnaswamiStageOps/Compatibility/Thms.lean)
`CDer.toSpecified` and `CDerOn.toSpecified` forget the extra premise.
`CDerOn.ofSpecified` and `cDerOn_iff_specified` give the reverse
direction when `¬ R false .roInv`. The equation flag is unrestricted.
The [checked client](../../../tests/ssa/krishnaswami/StageOps.lean)
uses this transport to prove validity of a region typed in the earlier calculus.

## Which safety theorem applies?

- [B5a](../../../Silmaril/SSA/KrishnaswamiStageOps/Conc/SafetySound/Thms.lean)
  works over an interpretation with any operation family and a moded safety
  relation satisfying its clauses. `CDerOn.reg_validIn` and `lab_validIn`
  exclude `roInv`, `eqEffectReg` and `eqEffectLab` at flag `false`.
  They require neither an SC machine nor effect generation. The induction
  gives `True` on equations and establishes no equational soundness.
- [SC run soundness](../../../Silmaril/SSA/KrishnaswamiStageOps/Conc/SoundRuns/Thms.lean)
  uses a valid lifted family, W1, local equivariant actions with no invention,
  effect generation and the laws for enabled rules. At this pin
  `CDerOn.soundRuns` still asks for `(scRuns T).RoInvAt Es .part` when
  read-only invariance is enabled. See also Silmaril’s earlier
  [segment-effect proof](run-invariance.md).
- [Atomic exchange](../../../Silmaril/SSA/KrishnaswamiStageOps/RA/Atomic/StageOps/Thms.lean)
  uses the existing [stage relation](../../../Silmaril/SSA/KrishnaswamiErasure/RA/Atomic/StageRel/Thms.lean).
  Given equivariant family application, `SSA.Designated.RAV.Atomic.aPart_xchg`
  proves the `OpXAt` clause for `xchgSpec` with freshness flag `False`.
  The annotation supplies a fraction and a family. The caller keeps the
  token, takes the resource at the value read and puts the resource at
  the value written. This is one operation clause.

## R7 on pool runs

The following `SSA.Pool.EquivR` lemmas compare outcomes and stuckness
in both directions. All require safe endpoints, W1 and equivariance of
the machine and invariant interpretation.

| Laws | Additional conditions |
| --- | --- |
| [`join_join`](../../../Silmaril/SSA/KrishnaswamiStageOps/Thread/PoolLawJoinR/Thms.lean), [`detach_past`, `detach_fork`](../../../Silmaril/SSA/KrishnaswamiStageOps/Thread/PoolLawDetachR/Thms.lean) | Monotone stop postcondition. `detach_past` excludes fork and stop. `detach_fork` changes the parent continuation. |
| [`fork_fork`](../../../Silmaril/SSA/KrishnaswamiStageOps/Thread/PoolLawForkForkR/Thms.lean) | Empty stop postcondition. The simulation admits renaming of fresh names. |
| [`fork_join`](../../../Silmaril/SSA/KrishnaswamiStageOps/Thread/PoolLawForkJoinR/Thms.lean) | Empty stop postcondition and `Tree.ChildStops c`. No return leaf lies below a child edge in `c`. This is a path condition, with no termination guarantee. |

`SSA.Pool.FJStoppedRel` records that the child has stopped in the ahead
case. The earlier relation and the [lock laws](krishnaswami-op-specs.md#which-laws-apply)
remain available.

## Lookup and verification

The [path table](delta-stage-ops.tsv) gives source paths, hashes and
public imports. Use the [record entries](erasure-records.tsv) first,
then the longest component prefix in the [name table](stage-ops-names.tsv),
then the [previous lookup](krishnaswami-op-specs.md#names-and-verification).
`SSA.NoLockset` generalizes the earlier model-specific predicate.
The three existing read-only lemmas accepting either assertion are
definitionally compatible with the new wording.

The Lean tree is `f01fd78a9e051af517787d6b4fb1be5afe7baa6a` and the
notes tree is `1add3e63038604c0bba6fe701f2c1e9aa929acf0`.
The comparison checks 770 imports, 20,114 public types (12,342 explicit
theorems) and 2,995 non-proof values. It uses structural or kernel
definitional equality after name and record conversion. It excludes
proof-term identity and generated helpers. Three hidden parser
descriptors are exercised through notation.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiStageOps.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiStageOps.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/StageOps.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 776 \
  KrishnaswamiStageOps KrishnaswamiOpSpecs KrishnaswamiErasure KrishnaswamiDesignations KrishnaswamiRunSafety \
  KrishnaswamiGuarded KrishnaswamiSyntax KrishnaswamiPoolLaws KrishnaswamiRuns \
  KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage KrishnaswamiCASUse \
  KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked \
  Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 \
  KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```

For CAS, shared allocation, unsharing and the proof of the SC read-only premise, see [atomic stage and SC safety](krishnaswami-stage-clauses.md).
