# Neel Krishnaswami’s operation specifications and run laws

**Neel Krishnaswami** wrote *ssa-v2* and its proofs. Silmaril publishes
them with his permission. This cut covers ten commits after
[run refinement and RA erasure](krishnaswami-erasure.md), through
`db2bf41d12833a510b8ee1587ae99ffde24d850b`. The
[notice](../../../NOTICES/KrishnaswamiSSA/README.md) records the original
`80df7eaef18731316a51ccf036a32b6eb662b033` pin and third-party credits.
Silmaril added the compatibility results, clients and comparison.

## Using an ordinary specification

The [operation family](../../../Silmaril/SSA/KrishnaswamiOpSpecs/Conc/OpSpec/Defs.lean)
`SSA.Specified.Ref.OpSpecs T` assigns each operation a specification and
a freshness predicate. The new [derivation](../../../Silmaril/SSA/KrishnaswamiOpSpecs/Conc/Rules/Thms.lean)
uses an annotation satisfying the side condition, a ghost argument and
an exchange. At each result the frame together with what the operation
takes must entail what it puts together with the remaining frame.

For `G : SSA.Designated.Ref.Specs I`, use `G.lift`. It preserves freshness,
lifts each specification and does not read the family's axioms. The
annotation is trivial and take and put are empty. `Spec.lift_exch_iff`
identifies exchange with `F.wk.Entails F'`. The four
[lifted rules](../../../Silmaril/SSA/KrishnaswamiOpSpecs/Conc/OpLift/Thms.lean)
`CDerOn.opL`, `opFreshL`, `congOpL` and `congOpFreshL` take the
unchanged frame as the rest.

```lean
module
import Silmaril.SSA.KrishnaswamiOpSpecs.Generic.Thms

namespace SSA.Specified.Ref
open Nom SepAlg Designated.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig}
  {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {G : Specs I}

example (A : Designated.Ref.Safety.Moded T G) (m : Mode) :
    ((Safety.Moded.liftEquiv T G A).rel m).toSafeRel = (A.rel m).toSafeRel := rfl

end SSA.Specified.Ref
```

The [compatibility header](../../../Silmaril/SSA/KrishnaswamiOpSpecs/Compatibility/Thms.lean)
proves both round trips, the family operation law and
`OpSpecs.flipEmp_lift_iff`. These are equivalences at a lift. They do
not identify arbitrary exchange specifications with ordinary ones.

## Which laws apply?

| Public entry point | Scope |
| --- | --- |
| [Structural rules](../../../Silmaril/SSA/KrishnaswamiOpSpecs/Generic/Thms.lean) | `SSA.Specified.Ref.CDerOn` supports arbitrary operation families. Substitution, framing, simulation and stoup replacement have individual rule-set premises. The shared judgment, terms and rule enumeration retain their earlier identities. |
| [`CDerOn.soundRuns`](../../../Silmaril/SSA/KrishnaswamiOpSpecs/Conc/SoundRuns/Thms.lean) | Uses valid **lifted** specifications, local equivariant actions that invent no names, W1 for joins, effect generation and the laws for enabled rules. Read-only invariance of segments and transfer to SC for effect equality are hypotheses when those rules are enabled. The region and label corollaries exclude those rules. |
| [Atomic RA transfer](../../../Silmaril/SSA/KrishnaswamiOpSpecs/RA/Atomic/RelabelRuns/Thms.lean) | Partial and total program triples, also after erasure, on the standard atomic machine. The typing is over lifted standard specifications. This gives no general soundness rule for an arbitrary CAS specification. |
| [`SSA.Designated.SC.EqSem.poolR`](../../../Silmaril/SSA/KrishnaswamiOpSpecs/Conc/EqPoolR/Thms.lean) | Requires safety of both trees and bidirectional run refinement. It implies the older pool equality. `sat_poolR_iff` characterizes the law obligations without assuming universal saturation. |
| [Choice and refinement](../../../Silmaril/SSA/KrishnaswamiOpSpecs/Conc/LePoolR/Thms.lean) | With equivariance, no invention, W1, locality and nonblocking actions, `r ⊕ s = s` means both regions are valid and `PoolLeAtR r s P`. This compares outcomes and stuckness at every precondition part and name set covering the environment and part. Equality is mutual refinement. |
| [Frame and forgetting](../../../Silmaril/SSA/KrishnaswamiOpSpecs/Thread/PoolLeRFrame/Thms.lean) | `SSA.Pool.LeRet.frame` requires safety without a stop on both sides, W1, equivariant invariant interpretation and a join with the frame. `LeR.forget` uses validity of both trees at the smaller name set and machine equivariance. |
| [Newlock–destroy](../../../Silmaril/SSA/KrishnaswamiOpSpecs/Thread/PoolLawNewlockR/Thms.lean) and [acquire–release](../../../Silmaril/SSA/KrishnaswamiOpSpecs/Thread/PoolLawReleaseR/Thms.lean) | Both require safe endpoints, W1, equivariance of machine and invariant interpretation, and a monotone stop postcondition. Acquire–release also needs the whole unheld lock cell. |

The [public client](../../../tests/ssa/krishnaswami/OpSpecs.lean) composes two
[standard-model refinements](../../../Silmaril/SSA/KrishnaswamiOpSpecs/Std/EqPoolR/Thms.lean)
and uses the typed deadlock example. A [nonblocking action](../../../Silmaril/SSA/KrishnaswamiOpSpecs/Std/ModelBlock/Thms.lean)
cannot yield an empty success set. It may fault, and a pool may deadlock.
See the independent [guarded SC equations](comparisons/guarded-equations.md)
for the obstruction to exchanging acquisitions and a checked restriction
in the earlier interpreted calculus.

## Names and verification

The [path table](delta-op-specs.tsv) gives source hashes and public imports
for changed paths and reassigned headers. Use the
[record table](erasure-records.tsv) for its exact entries. Otherwise use
the longest component prefix in the [name table](op-specs-names.tsv),
then the [earlier lookup](krishnaswami-erasure.md#record-layouts-and-public-imports).
`OpSpec` and `SafeRel.OpXAt` changed source files but retain their
designated identities. The generic [thread parts](../../../Silmaril/SSA/KrishnaswamiOpSpecs/Conc/ThreadParts/Thms.lean)
no longer need a model. Three short support and lockset facts have new
names so lower layers can use them without importing the old higher layers.

The Lean tree is `ff057eb4873805d48c1f96d5cdbd8194c9a67cf8`.
The notes tree is `72eddfe6da21583bc50ee9448c8d2cfc33e7a225`.
The comparison covers 764 source imports, 20,009 public types
(12,251 explicit theorems) and 2,984 non-proof values.
18,796 names keep their targets, 1,117 change targets and 96 are new.
The 16 source names dropped here remain available through the earlier imports.
The comparison uses structural or kernel definitional equality, with
the preceding record conversions. It excludes proof-term identity and
generated helpers. Three parser descriptors are tested through their
notation because module imports hide their reduction.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiOpSpecs.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiOpSpecs.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/OpSpecs.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 770 \
  KrishnaswamiOpSpecs KrishnaswamiErasure KrishnaswamiDesignations KrishnaswamiRunSafety \
  KrishnaswamiGuarded KrishnaswamiSyntax KrishnaswamiPoolLaws KrishnaswamiRuns \
  KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage KrishnaswamiCASUse \
  KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked \
  Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 \
  KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```

For the next release see [partial read-only invariance, atomic exchange and fork laws](krishnaswami-stage-ops.md).
