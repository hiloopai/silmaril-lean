# Neel Krishnaswami’s concrete atomic stage and typing validity

**Neel Krishnaswami** wrote *ssa-v2* and its proofs. Silmaril publishes
them with his permission. This release covers four commits after
[the atomic stage](krishnaswami-stage-clauses.md) through
`e1f18b62aefa62af75276aac76d6e8d9d032bd37`. See the
[notice](../../../NOTICES/KrishnaswamiSSA/README.md) for the original
`80df7eaef18731316a51ccf036a32b6eb662b033` pin and third-party credits.
Silmaril supplied the scheduling compatibility theorem, clients and comparison.

For the next step, see [the atomic run triple and SC pool laws](krishnaswami-run-triples.md).

## From typing to stage validity

Use [StageSound.Thms](../../../Silmaril/SSA/KrishnaswamiStageSound/RA/Atomic/StageSound/Thms.lean).
The input is a derivation in `SSA.Lockset.Ref.CDerOn`. The following
theorems live under **`SSA.Designated.RAV.Atomic.CDerOn`**.

| Derivation | General family | Concrete instance | Conclusion |
| --- | --- | --- | --- |
| Region | `reg_valid_stage` | `reg_valid_inst` | `(aPart T app).ValidReg L r P` |
| Label | `lab_valid_stage` | `lab_valid_inst` | `(aPart T app).ValidLab L t M` at every exit |

All four use `aSpecs`. At flag `false`, the allowed rules must
exclude `roInv`, `eqEffectReg` and `eqEffectLab`. Both modes select
the same relation. Effect generation, an SC machine and restrictions on
the equation flag are unnecessary. The results establish typing safety.
They give no termination or equational soundness guarantee.

For the general family, application of a family to a value must be
equivariant. The concrete instance supplies this fact and the precision
required for shared allocation.

```lean
module
import Silmaril.SSA.KrishnaswamiStageSound.RA.Atomic.StageSound.Thms

namespace SSA.Designated.RAV.Atomic
open Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.RAV.Atomic

example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] (Q : Counting.IFam 𝔸) :
    ((aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul).sp (.inr .allocAt)).side Q :=
  iapp_precise Q

end SSA.Designated.RAV.Atomic
```

[StageInst.Thms](../../../Silmaril/SSA/KrishnaswamiStageSound/RA/Atomic/StageInst/Thms.lean)
exports `iThr`, `iSafety`, `isemW`, `iapp_precise` and `semUp_isemW`.
The family and formula types are `SSA.RAV.Atomic.Counting.IFam` and
`Counting.IFml`, including lock, counter and message families. The model
uses names for thread and lock identifiers and level zero for every formula.

`isemW` interprets bits, points-to, empty, false, atomic tokens and
separating conjunction on the stage state. Lifting through erasure, with
currency at the supplied view, gives exactly the earlier `Counting.isem`
on histories. Precision is proved for `Counting.iapp Q u` at every
value. The [checked client](../../../tests/ssa/krishnaswami/StageSound.lean)
uses the counter family to show that a failed CAS reports a number.
For physical exits and frames see the separate
[bridge from the stage](comparisons/mixed-sc-bounds.md#from-the-stage-to-physical-memory).

## When a fork can move

The SC proofs at `77afde9` extend [R7 on pool runs](krishnaswami-stage-ops.md#r7-on-pool-runs).
Under `SSA.Pool`, the following equations preserve outcomes and
possible stuckness in both directions.

| Theorem | Code moved | Locality and total safety |
| --- | --- | --- |
| [`EquivR.fork_first`](../../../Silmaril/SSA/KrishnaswamiStageSound/Thread/PoolLawForkFirstR/Thms.lean) | Run the child body `c` first, then the parent prefix `d` and continuation. | `c` has only local nodes and is totally safe on the child part. `Tree.ChildStops d` forbids return below a child edge in `d`. |
| [`EquivR.fork_past`](../../../Silmaril/SSA/KrishnaswamiStageSound/Thread/PoolLawForkPastR/Thms.lean) | Move the parent prefix `d` before the fork. | `d` has only local nodes and is totally safe on the parent part. |

The total safety premise ranges over **every** split with the child
part in the fork precondition. Both endpoints must be safe with empty
stop postcondition. Both theorems require W1, equivariance of machine
and invariant interpretation, no invention, frame preservation, and
`M.step a w ≠ some ∅` for every action and state. This last condition
rules out a blocked model action. It does not rule out faults or deadlocks.

[`StLe`](../../../Silmaril/SSA/KrishnaswamiStageSound/Thread/PoolStLe/Thms.lean)
transfers stuckness up to a permutation fixing the known names.
`RunsFirstNoAct` allows finite tests on pools with no thread at a
model action, including nonempty dead pools. Silmaril’s
[`RunsFirstNoAct.toRunsFirst`](../../../Silmaril/SSA/KrishnaswamiStageSound/Compatibility/Thms.lean)
recovers the earlier scheduling property. `OneLdSound` replaces the
`Good` premise of `OneLd` by `Sound` and keeps the known-name
condition. The older predicates and proofs remain available.

## Source correspondence and verification

The [path table](delta-stage-sound.tsv) records changed paths, hashes
and public imports. `fff51e4` changes only the notes. The two RA
modules are from `368b792b` and `e1f18b62`. For declaration lookup,
use the exact [record entries](erasure-records.tsv), then the longest
component prefix in the [name table](stage-sound-names.tsv), then the
[preceding release](krishnaswami-stage-clauses.md#source-correspondence-and-checks).

The Lean tree is `cf5c7da2eb5c2f39e48e7e813691f386fe5d4da0` and the
notes tree is `e6610e6d8811c3cc6f13451d43a01975f8561845`.
The comparison covers 779 imports, 20,206 public types (12,416 explicit
theorems) and 3,012 non-proof values. It uses structural or kernel
definitional equality after name and record conversion. It excludes
proof-term identity and generated helpers. Three parser descriptors
are tested through notation.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiStageSound.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiStageSound.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/StageSound.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 785 \
  KrishnaswamiStageSound KrishnaswamiStageClauses KrishnaswamiStageOps KrishnaswamiOpSpecs KrishnaswamiErasure KrishnaswamiDesignations KrishnaswamiRunSafety \
  KrishnaswamiGuarded KrishnaswamiSyntax KrishnaswamiPoolLaws KrishnaswamiRuns \
  KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage KrishnaswamiCASUse \
  KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked \
  Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 \
  KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```
