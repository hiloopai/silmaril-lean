# Neel Krishnaswami’s pool equations on runs

**Neel Krishnaswami** wrote *ssa-v2* and the proofs in
[`KrishnaswamiPoolLawsR`](../../../Silmaril/SSA/KrishnaswamiPoolLawsR/Thms.lean).
Silmaril publishes them with permission at `3548d4609196fb85f5663512b73679f7edd3fe5a`.
The [notice](../../../NOTICES/KrishnaswamiSSA/README.md) records the original
`80df7eaef18731316a51ccf036a32b6eb662b033` pin and third-party credits.
Silmaril added the comparisons in `SSA.Designated.Ref.PoolSwitch` and the
[client](../../../tests/ssa/krishnaswami/PoolLawsR.lean).

**This pin adds the proofs alongside the old law table.** In
`notes/concurrent/refinement.md` §4.14 at `a441ece4e35d27052668bcae6e5d6c80b7911760`,
Krishnaswami proposes switching the standard model to the order that observes
possible stuckness and dropping the law that swaps two acquisitions.
At this pin `Std.poolEq` still uses four clauses. `Std.poolEqR` adds the
fifth. The old table cannot be used unchanged with the new equality.

## Which equations survive?

[Compare the sets of equations](../../../Silmaril/SSA/Refinement/PoolSwitch/Standard/Thms.lean)
in the standard model, on any infinite type of names with decidable equality.
`equations E` contains region **and** label judgements that hold in `E`.
It makes no claim about derivability.

```lean
module
import Silmaril.SSA.Refinement.PoolSwitch.Standard.Thms

open SSA.Designated.SC.Std SSA.Designated.Ref.PoolSwitch

example : equations (teqEq ℕ) ⊂ equations (poolEqR ℕ) ∧
    equations (poolEqR ℕ) ⊂ equations (poolEq ℕ) :=
  ⟨teq_ssubset_poolR, poolR_ssubset_pool⟩
```

Both inclusions use Krishnaswami’s semantics. Equality at a type implies
run equality by P7, using (I0), which excludes `some ∅` as the result
of a model action. Forgetting stuckness uses the safety of the endpoints
already required by `EqSem.poolR`. It needs no (I0).

| Converse | Witness | What it shows |
| --- | --- | --- |
| Run to type | [`lockL_le_poolR_not_teq`](../../../Silmaril/SSA/KrishnaswamiPoolLawsR/Std/LeTEqR/Thms.lean) | After creating a fresh lock, returning left refines the choice of returning left or right on runs. The choice equation encoding this refinement fails at the type. |
| Four clauses to runs | [`n1_not_leR`](../../../Silmaril/SSA/KrishnaswamiPoolLawsR/Std/Stuck/Thms.lean) | At a half share, acquiring and releasing before exit can get stuck beside an environment holding the lock. Immediate exit cannot. At each valuation one part witnesses failure for **all** sets of known names. |

For the six statements in §4.14(b), keep `poolLeAt_acquire_release`,
`ceqReg_acquire_release_le`, `ceqReg_acquire_release_le_std` and `n1_le`
on the four-clause side. The unit facts `unit_choice_acquire_release`
and `n1_unit` still hold. The client pairs `n1_unit` with the failure
of the run inequality.

## Can the historical laws justify a run equation?

[`sat_iff_validSwaps`](../../../Silmaril/SSA/Refinement/PoolSwitch/Thms.lean)
assumes inner satisfaction and the fourteen `PoolThreadLawsR`. Then
satisfaction of the entire historical outer table is equivalent to
[`ValidSwaps`](../../../Silmaril/SSA/Refinement/PoolSwitch/Defs.lean).
This tests both acquisition orders **only when both regions are valid**
at the same assertion and label type. The necessity uses the actual
`CLaw.acquireAcquire` constructor. The sufficiency splits off that
shape and uses Krishnaswami’s `poolEqAtR_ofLaws` elsewhere.

[`TwoLocks.valid`, `fails` and `not_sat`](../../../Silmaril/SSA/Refinement/PoolSwitch/TwoLocks/Thms.lean)
transport the [typed two-lock example](comparisons/thread-axioms.md)
to the designated model on natural-number names. With two half shares,
both orders are valid and four-clause equivalent. One admits joint
deadlock in an environment where the other does not. Thus **no** choice
of effect semantics, algebra or axioms supplies the outer `Sat` premise
there. This is a different example from N1.

## Choosing a theorem

The general SC derivation theorems use equivariance, no invention, W1,
locality, valid ordinary specifications, `ActValid` and axioms sound for
equality at a type. They ask for outer `Sat`, `DetSound` and unrestricted
`Unif` **only when** the respective rule is enabled. Contextual observation
also needs a nonempty formula type. The conclusions retain the safety
premises of stage 1.

| Need | Public entry points and limits |
| --- | --- |
| Valid endpoints and run equality | [`SSA.Lockset.Ref.CDerOn.poolEqAtR_thr`, `ctxEq_thrR`](../../../Silmaril/SSA/KrishnaswamiPoolLawsR/Conc/EqPoolHolesR/Thms.lean). The latter gives ordinary `out`. For SC `out⁺` use [`ctxEqR_thr`](krishnaswami-pool-contexts.md#starting-from-a-region-equation) with (I0). |
| Typed context and erasure | [`SSA.Lockset.Ref.CCtxDer.poolR_plug_of_eq_thr`, `out_eq_of_eq_thrR`, `out_er_eq_of_eq_thrR` and `CDerOn.ctxEqAt_thrR`](../../../Silmaril/SSA/KrishnaswamiPoolLawsR/Conc/EqTEqCtxR/Thms.lean). The context may use its own rules. The erased programs have equal `out` and neither faults. |
| Standard outer derivation | The [seven standard theorems](../../../Silmaril/SSA/KrishnaswamiPoolLawsR/Std/EqPoolRThr/Thms.lean) ask for outer `hSat` **unconditionally**. See the obstruction above. For rules disabling the outer law use the general theorem. For inner equations see the [earlier release](krishnaswami-run-triples.md#sc-pool-equality-on-runs). |
| Unit predicates and effects | [`CEqReg.unit_iffR`](../../../Silmaril/SSA/KrishnaswamiPoolLawsR/Conc/UnitPredR/Thms.lean) preserves each unit predicate. [`not_keepsEffAt_poolR`](../../../Silmaril/SSA/KrishnaswamiPoolLawsR/Conc/EqPoolRNoEff/Thms.lean) separates the full effect clause for predicates other than `nb` using a precise inhabited invariant. The whole-lock acquisition example separates **every** predicate, including `nb`, also [at the standard model](../../../Silmaril/SSA/KrishnaswamiPoolLawsR/Std/EqPoolRNoEff/Thms.lean). |
| RA context | [`eqPoolR R`, `CEqReg.ctxEq_raR`, `CDerOn.ctxEq_thr_raR_of_sat`](../../../Silmaril/SSA/KrishnaswamiPoolLawsR/RA/Adequacy/Thms.lean) use run equality of the **underlying SC machine** and conclude ordinary RA `out`. With (I0) and type-sound axioms, [`sat_eqPoolR_ra_iff`](../../../Silmaril/SSA/Refinement/PoolSwitch/RA/Thms.lean) reduces the law premise exactly to `ValidSwaps`. |

The proposed switch would change the standard judgement and remove one
law constructor. This cut changes neither. It does not establish RA
`out⁺`, stage 2 validity, unrestricted uniformity, an unconditional
deterministic-choice rule or new read-only invariance.

For erasure when no execution machine is given, see the
[interpretation-based bridge](krishnaswami-interp-erasure.md). It also
applies to the atomic CAS program.

## Source correspondence and verification

The [path and hash table](delta-pool-laws-r.tsv) covers three commits
since [`9daa368d`](krishnaswami-pool-contexts.md#source-correspondence-and-verification).
`a441ece4` changes only notes. `0ae3b7d` adds `CJudg.SemIn.tySafe` and
reproves `CDerOn.soundIn` by step induction (B5b). Use
[`SSA.Lockset.Ref.CDerOn.soundIn_step`](../../../Silmaril/SSA/KrishnaswamiPoolLawsR/Conc/Sound/Thms.lean)
for the new proof. Its statement is unchanged. It delegates safety to
`CStep.safeIn` except for read-only invariance and the two effect rules.
The original `soundIn` and its consumers remain available. `3548d460`
adds seven SC files and extends SC contexts, N1 and RA adequacy.
The earlier N1 theorem keeps its name and proof. The stronger one-part
statement drives the new counterexample.

For RA alone, import [`Silmaril.SSA.KrishnaswamiPoolLawsR.RA.Thms`](../../../Silmaril/SSA/KrishnaswamiPoolLawsR/RA/Thms.lean).
It exports 35 existing SC names now needed by this layer, including
`SSA.SC.Pool.ShowsStuckS`, without importing the SC umbrella.

Use the [record entries](erasure-records.tsv), then the longest component
prefix in the [new name table](pool-laws-r-names.tsv), then the preceding
release’s mappings. The Lean tree is `32a3dc5f020d880d7877349d0983d1034889f428`
and the notes tree is `e08278ffed575ad4e89a4e5d84b02c457ec3a759`.
The comparison checks 803 imports, 20,418 public types (12,578 explicit
theorems) and 3,031 non-proof values by structure or kernel definitional
equality after name and record conversion. It excludes proof-term identity
and generated helpers. Three parser descriptors are tested by notation.

There are 31 new public declarations and one alternate proof. The
transitive audit of the port and its predecessors covered 112,596 local
constants. A separate audit covered all 26 constants of `PoolSwitch`.
Both reached only `propext`, `Classical.choice` and `Quot.sound`.

```sh
port=Silmaril.SSA.KrishnaswamiPoolLawsR.Thms
extra=Silmaril.SSA.Refinement.PoolSwitch
make check CHECK_TARGETS="+$port +$extra.Standard.Thms +$extra.TwoLocks.Thms +$extra.RA.Thms"
for m in "$port" "$extra.Standard.Thms" "$extra.TwoLocks.Thms" "$extra.RA.Thms"
do
  lake env leanchecker --fresh "$m" || exit 1
done
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/PoolLawsR.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 809 \
  KrishnaswamiPoolLawsR KrishnaswamiPoolContexts KrishnaswamiRunTriples KrishnaswamiStageSound KrishnaswamiStageClauses KrishnaswamiStageOps \
  KrishnaswamiOpSpecs KrishnaswamiErasure KrishnaswamiDesignations KrishnaswamiRunSafety \
  KrishnaswamiGuarded KrishnaswamiSyntax KrishnaswamiPoolLaws KrishnaswamiRuns \
  KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage KrishnaswamiCASUse \
  KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked \
  Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 \
  KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```
