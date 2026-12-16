# Neel Krishnaswami’s atomic stage and SC safety on runs

**Neel Krishnaswami** wrote *ssa-v2* and the proofs in this release.
Silmaril publishes them with his permission. The
[notice](../../../NOTICES/KrishnaswamiSSA/README.md) records the original
`80df7eaef18731316a51ccf036a32b6eb662b033` pin and third-party credits.
This cut covers five commits after the [partial read-only rule](krishnaswami-stage-ops.md)
through `ba3d87698082dbf9c06f1f019977db8371870361`. Silmaril added
the CAS postcondition lemmas, clients and comparison.

## Use the atomic stage

Import [StageSafety.Thms](../../../Silmaril/SSA/KrishnaswamiStageClauses/RA/Atomic/StageSafety/Thms.lean)
for `SSA.Designated.RAV.Atomic.aSpecs` and `aSafety`.
The thread model `T` interprets the extended signature. A family `Q`
assigns a formula `app Q v` to a value `v`. Application must commute
with finite permutations. The following client extracts the CAS clause
from the assembled safety relation.

```lean
module
import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageSafety.Thms

namespace SSA.Designated.RAV.Atomic
open Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.RAV.Atomic

example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
    {𝒩 : sig.ThrDes} (T : Ref.ThrModel (interp 𝔸 Fam) 𝒩) (app : Fam → Val 𝔸 → T.Fml)
    (he : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    (aPart T app).OpXAt (casSpec T app he) False :=
  (aSafetyPart T app he).op (.inr .cas)

end SSA.Designated.RAV.Atomic
```

`False` is the freshness flag. Only ordinary allocation and shared
allocation give a fresh result. `aPart_op` proves the operation clause
for the entire family. `aSafetyPart` combines it with the [stage
relation](../../../Silmaril/SSA/KrishnaswamiErasure/RA/Atomic/StageRel/Thms.lean)
and its observation and thread laws. `aSafety` uses **the same safety
relation at both modes**. The total index gives no termination guarantee.

The [generic typing theorem](../../../Silmaril/SSA/KrishnaswamiStageOps/Conc/SafetySound/Thms.lean)
accepts this moded relation. It excludes `roInv`, `eqEffectReg` and
`eqEffectLab` at the typing flag. It makes no claim on equations.
For the passage from `aPart` to physical memory, see
[`stage_valid` and the mixed-pool bounds](comparisons/mixed-sc-bounds.md#from-the-stage-to-physical-memory).
That bridge needs an initial world and a holding satisfying the precondition.
The SC result below uses a lifted family.

## What a caller supplies and receives

For each result, the frame together with what is **taken** must entail
what is **put** together with the remaining frame. Write `Q(v)` for
the lifted resource described by the family. See the
[exchange interface](krishnaswami-op-specs.md#using-an-ordinary-specification).

| Clause | Condition and result | Take / put |
| --- | --- | --- |
| [`aPart_allocAt`](../../../Silmaril/SSA/KrishnaswamiStageClauses/RA/Atomic/StageAlloc/Thms.lean) | The family is precise at **every** value. Allocate from the empty part and obtain a whole token at a fresh location. | Empty / `Q(initial)` |
| [`aPart_cas`](../../../Silmaril/SSA/KrishnaswamiStageClauses/RA/Atomic/StageOps/Thms.lean), success | Keep the fractional token with the same family. Return `.inr .unit`. | `Q(expected)` / `Q(new)` |
| `aPart_cas`, failure | Keep the token. Return `.inl y` with `y ≠ expected` and a witness that the family at `y` is satisfiable. | Empty / empty |
| [`aPart_xchg_via_split`](../../../Silmaril/SSA/KrishnaswamiStageClauses/RA/Atomic/StageOps/Part1/Thms.lean) | Keep the token and return the value read. | `Q(read)` / `Q(new)` |
| [`aPart_unshare`](../../../Silmaril/SSA/KrishnaswamiStageClauses/RA/Atomic/StageAlloc/Thms.lean) | Replace a whole token by ordinary points-to ownership at the value returned. | `Q(read)` / empty |
| [`aPart_old`](../../../Silmaril/SSA/KrishnaswamiStageClauses/RA/Atomic/StageOld/Thms.lean) | Read, write, allocate, free and flip use `oldSpec` lifted to the stage. `aSafe_std` proves their clauses directly on the RA machine. | Empty / empty |

The CAS side condition is trivial. Satisfiability at failure gives
pure consequences without transferring ownership. Silmaril’s
[case lemmas](../../../Silmaril/SSA/KrishnaswamiStageClauses/RA/Atomic/StageOps/Cases/Thms.lean)
`casSpec_post_success_iff`, `casSpec_post_failure_iff` and
`casSpec_failure_fact` make this distinction explicit.
The [checked client](../../../tests/ssa/krishnaswami/StageClauses.lean)
excludes a forbidden value using emptiness of the family at that value.
See also the [CAS outcome comparison](comparisons/cas-outcomes.md).

## SC segment effects and run validity

[EffSafe](../../../Silmaril/SSA/KrishnaswamiStageClauses/Conc/EffSafe/Thms.lean)
proves `SSA.Machine.PiSafeRev.safeD` using the segment laws, W1 for
joins and frame preservation by actions. With W1 and local actions,
`SSA.Designated.SC.CEffReg.validReg` gives SC safety for an effect
having at least one predicate. Applying it at `.ro` proves
`SSA.Designated.Ref.scRuns_roInv` for arbitrary added invariants.
`scRuns_roInvAt` supplies the clause for either mode.

This proof uses **segment effects**. [Decision 69](comparisons/partial-locksets.md)
still requires a lockset-free invariant in the partial typing rule.
Comparison of outcomes alone does not supply the segment premise. See
Silmaril’s independent [K3 proof for the earlier calculus](run-invariance.md).

The [run theorems](../../../Silmaril/SSA/KrishnaswamiStageClauses/Conc/SoundRuns/Thms.lean)
retain `SSA.Lockset.Ref.CDerOn`, a lifted family of valid ordinary
specifications, W1, equivariance, no invention and locality.

| Public theorem | Further premises |
| --- | --- |
| `soundRunsWithRo` | Effect generation and the laws for enabled rules, including transfer and preservation for effect equality. The old `soundRuns` premise for read-only invariance is discharged. |
| `semIn_runs_with_roInv`, `reg_validRuns_with_roInv`, `lab_validRuns_with_roInv` | Effect generation. Exclude both effect-equality typing rules. Semantic equality in the first result requests safety of both sides. |
| `reg_validRuns_of_noRoInv`, `lab_validRuns_of_noRoInv` | Exclude the read-only and both effect-equality typing rules. No effect interpretation or generation proof is needed. |

## Source correspondence and checks

The [path table](delta-stage-clauses.tsv) covers changed files and
reassigned imports. `0632a71e` and `adcf8c4a` add SC validity.
`37a100cb` adds CAS and factors the exchange proof. `ecb288c7` adds
shared allocation and unsharing. `ba3d8769` moves `mem_supp_self`
to `StageOps` and adds `StageOld` and `StageSafety`.
Two return-support helpers were removed upstream. The revised source
uses the generic machine lemmas, here named `SSA.Machine.ret_supported`
and `supported_ret_subset`. Where a proof only switches to those
lemmas, the public header continues to use the earlier checked proof.
Both historical helpers remain available.

Use the exact [record entries](erasure-records.tsv), then the longest
component prefix in the [name table](stage-clauses-names.tsv), then
the [earlier lookup](krishnaswami-stage-ops.md#lookup-and-verification).
The comparison adds 44 names and changes seven targets. Besides the four
run theorems and exchange, the [ordinary allocation and operation proofs](../../../Silmaril/SSA/KrishnaswamiStageClauses/RA/Atomic/Old/Thms.lean)
are named `ATriple.alloc_of_fresh` and `aSafe_old_op_of_opQ` under
`SSA.RAV.Atomic.Protocols`. Existing derivations and specifications
keep their identities.

The Lean tree is `5ae9ebb37c4b4c02e0c700f6c852c4bfcdae36f9` and the
notes tree is `063b967ada00fc252c6c6f5334a65bc744a6021c`.
The comparison covers 774 imports, 20,156 public types (12,374 explicit
theorems) and 3,005 non-proof values. It uses structural or kernel
definitional equality after name and record conversion. It excludes
proof-term identity and generated helpers. Three parser descriptors
are tested through notation.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiStageClauses.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiStageClauses.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/StageClauses.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 780 \
  KrishnaswamiStageClauses KrishnaswamiStageOps KrishnaswamiOpSpecs KrishnaswamiErasure KrishnaswamiDesignations KrishnaswamiRunSafety \
  KrishnaswamiGuarded KrishnaswamiSyntax KrishnaswamiPoolLaws KrishnaswamiRuns \
  KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage KrishnaswamiCASUse \
  KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked \
  Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 \
  KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```

For the next release see [concrete formulas, typing validity and fork scheduling](krishnaswami-stage-sound.md).
