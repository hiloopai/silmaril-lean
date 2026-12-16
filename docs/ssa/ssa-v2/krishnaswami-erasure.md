# Neel Krishnaswami’s run refinement and RA erasure

**Neel Krishnaswami** wrote *ssa-v2* and these proofs. Silmaril publishes
them with his permission. This release covers the 13 commits from
[signature designations](krishnaswami-designations.md) through
`38a3f6c3eb04c11840c4aebe570a09fdc1219ede`. The
[notice](../../../NOTICES/KrishnaswamiSSA/README.md) records
`80df7eaef18731316a51ccf036a32b6eb662b033` and third-party credits.
The record conversions, clients and comparison are Silmaril additions.
For the later calculus and pool laws, see
[operation specifications and run laws](krishnaswami-op-specs.md).

## Can a stage use the RA safety laws without an SC machine?

Yes. [`SSA.RAV.Erasure`](../../../Silmaril/SSA/KrishnaswamiErasure/RA/Over/Thms.lean)
contains the memory algebra, erasure and view currency laws. It requires
neither a state lift nor an SC action machine. Given this record, an
RA machine, a thread interpretation and an exit-clause family, use
[`SSA.Designated.Ref.xPart`](../../../Silmaril/SSA/KrishnaswamiErasure/RA/SafetyX/Defs.lean).

| Law | Extra premise or specialization |
| --- | --- |
| [`xPart_frame`, `xPart_seq`, `xPart_loop`, `xPart_forget`](../../../Silmaril/SSA/KrishnaswamiErasure/RA/SafetyX/Thms.lean) | Framing needs growing views. Sequencing and looping need the names condition on exits. Forgetting needs machine equivariance and the equivariance and forgetting conditions on clauses. |
| [`xPart_fork` through `xPart_destroy`](../../../Silmaril/SSA/KrishnaswamiErasure/RA/SafetyXThread/Thms.lean) | Thread and lock clauses for this relation. The loop law is partial safety. |
| [`raPart_eq_xPart`](../../../Silmaril/SSA/KrishnaswamiErasure/RA/SafetyRel/Thms.lean) | For an existing `Over`, take its erasure, its RA machine and the constant `none` family. The new proofs of earlier laws have the suffix `_via_xPart`. |
| [`SSA.Designated.RAV.Atomic.aPart`](../../../Silmaril/SSA/KrishnaswamiErasure/RA/Atomic/StageRel/Defs.lean) | The stage erases histories, retains cells and uses the four atomic clauses. `interp.Observable` is `NoCell`, closure under dropping cells. |

The [observation proof](../../../Silmaril/SSA/KrishnaswamiErasure/RA/Atomic/StageRel/Thms.lean)
uses that policy for the ghost read. The stage laws below do not by
themselves supply an instruction specification or a typed CAS derivation.

```lean
module

import Silmaril.SSA.KrishnaswamiErasure.RA.Atomic.StageRel.Thms

namespace SSA.Designated.RAV.Atomic

open Nom SSA.RAV.Atomic
open scoped ProdAlg

example {𝔸 Fam : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fam]
    {N : sig.ThrDes} (T : Ref.ThrModel (interp 𝔸 Fam) N) (app : Fam → Val 𝔸 → T.Fml)
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    (aPart T app).Seq ∧ (aPart T app).Observe ∧ (aPart T app).Forget :=
  ⟨aPart_seq, aPart_observe, aPart_forget happ⟩

end SSA.Designated.RAV.Atomic
```

## When does a comparison preserve validity on runs?

See the [public client](../../../tests/ssa/krishnaswami/Erasure.lean) for
a proof with a fixed exit predicate and a counterexample with locksets
`∅` and `{0}`. The following extensions use the
[earlier run orders](krishnaswami-run-safety.md).

| Public result | Scope |
| --- | --- |
| [`SSA.Machine.TEqRev.equivR`](../../../Silmaril/SSA/KrishnaswamiErasure/Thread/PoolLeRTEq/Thms.lean) | P7 includes stuck endpoints. Requires W1, persistent actions, equivariance, no invention, equivariant formulas, monotone exit and stop predicates, and no blocking action step (`≠ some ∅`). |
| [`SSA.Pool.LeR.fork`](../../../Silmaril/SSA/KrishnaswamiErasure/Thread/PoolLeRFork/Thms.lean) | Both forks must be run-valid and both continuations compared at every allowed split and fresh name. |
| [`SSA.Pool.LeRet.dagger`](../../../Silmaril/SSA/KrishnaswamiErasure/Thread/PoolLeRLoop/Thms.lean) | Run order with the empty stop predicate. Requires supported bodies, a monotone invariant, tree safety of **both** bodies and comparison at invariant entries. |
| [`SSA.Designated.SC.CEqReg.validRuns_ofPool`](../../../Silmaril/SSA/KrishnaswamiErasure/Conc/SubRuns/Thms.lean) | Subsumption at any exit label type along a pool equation. The pool semantics still takes `PoolDaggerLe`. |
| [`SSA.Designated.Ref.scRuns_roInv_of`](../../../Silmaril/SSA/KrishnaswamiErasure/Conc/RoRuns/Thms.lean) | Requires validity and a run guarantee of one unchanged-part result or no result. Either the invariant or the post must ignore the lockset. The return example refutes unrestricted intersection of the two lockset predicates. |

## Record layouts and public imports

The [thread model](../../../Silmaril/SSA/KrishnaswamiErasure/Conc/Model/Thms.lean)
now has a `ThrNames` parent. Use `SSA.Designated.Ref.NamedThrModel`
for the new constructor and `.flat` to index earlier syntax. In the
other direction use `.groupNames`. The analogous machine pair is
`SSA.RAV.OverErasure` and `SSA.RAV.Over`, with `.flat` and
`.groupErasure`. Both round trips for both records reduce to the
identity. The record layouts remain distinct.

The [umbrella](../../../Silmaril/SSA/KrishnaswamiErasure/Thms.lean)
retains the four layer imports and all earlier releases. The new Generic
[`poolPost`](../../../Silmaril/SSA/KrishnaswamiErasure/Conc/PostP/Thms.lean)
makes the postcondition available independently of SC validity.
Nine modules moved from `lean/SSA/RA/Atomic` to `lean/SSA/RA`.
The [path table](delta-erasure.tsv) pairs each added or changed module with its
SHA-256 and public import. A removed path has no current digest or
header. Its historical public imports remain usable.

For a source name use the [record table](erasure-records.tsv) first.
It pairs structured declarations with the flat API used in existing
theorem types. Otherwise use the longest component prefix in the
[name table](erasure-names.tsv), then the
[preceding lookup](krishnaswami-designations.md#scope-and-checks).

## Verification

The Lean tree is `c08d173511aa0662b16b8efbefab30fd621c4b56`.
The notes tree is `0bfadba184bf7745a0694775782c1a688601f986`.
Of the current source names, 19,734 keep their earlier public targets,
145 are new at this cut and 50 have new targets. The preceding release
also exports the equivalents of all 45 names absent from this cut.

The comparison checks 752 source imports, 19,929 public types
(12,186 explicit theorems) and 2,972 non-proof values. It checks the
native record declarations and compares consumers under the flat
mapping by structure or kernel definitional equality. Proof terms
and generated helpers are outside the identity comparison.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiErasure.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiErasure.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/Erasure.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 758 \
  KrishnaswamiErasure KrishnaswamiDesignations KrishnaswamiRunSafety KrishnaswamiGuarded KrishnaswamiSyntax KrishnaswamiPoolLaws \
  KrishnaswamiRuns KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage \
  KrishnaswamiCASUse KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked \
  Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 KrishnaswamiRevised \
  KrishnaswamiExtensions Krishnaswami
```
