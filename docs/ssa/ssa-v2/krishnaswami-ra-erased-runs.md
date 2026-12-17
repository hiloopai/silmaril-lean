# From SC validity on erased parts to a framed RA triple

[**Neel Krishnaswami**][notice], *ssa-v2*,
`lean/SSA/RA/SafetyRunsErase.lean` and
`notes/concurrent/total-runs.md` §§5.2 and 9,
revision `63e9a0d7f722db5903860cc7a6fef1b6679a1658`.

For the later choice of hereditary total validity, see
[RA soundness at Decision 76](krishnaswami-ra-total-mode.md).

**Partial validity in Krishnaswami’s RA-R1 relation is exactly SC
validity on runs.** A closed main thread with this validity also
has a guarantee on the native release–acquire scheduler. The
interpretation and the joint soundness theorem are Krishnaswami’s.
The passage to native executions uses
[Silmaril’s earlier proofs](comparisons/ra-erased-runs.md).

Import [`Silmaril.SSA.KrishnaswamiRAErasedRuns.Thms`][api] for
both. For the author module alone use
[`Silmaril.SSA.KrishnaswamiRAErasedRuns.RA.SafetyRunsErase.Thms`][source].
Its declarations live in `SSA.V63e9a0d7` and are also available
at their original names in `SSA.Ref` and `SSA.RAV`.

## What does the new relation check?

Choose a non-atomic RA machine `R : SSA.RAV.Over I.Mt Mem`.
An RA holding includes a view, history, tokens and an obligation.
The view must be current on the owned history. In partial mode,
check the SC tree on runs at the **erased** part. Total mode keeps
the existing relation `raTot`. The finite name bound still applies
to the native holding.

| Question | Krishnaswami’s API |
| --- | --- |
| Does erasure lose any input to the validity test? | [`Ref.raSectRuns`][defs] lifts each SC part within its name bound. `raRuns_validAt_iff`, `raRuns_validReg_sc` and `raRuns_validLab_sc` give both directions. |
| What does a judgment mean? | `Ref.raRunsSafety_safeIn_iff` identifies the safety clause. `Ref.CJudg.semInOrder_raRuns` identifies the full judgment, with inductive run effects and the supplied SC equality at each flag. |
| Can a partial program be replaced or strengthened? | `Ref.raRuns_sub_leRet` permits one-way SC refinement at the erased part. `raRuns_roInvAtR` uses the lockset-free condition on the added assertion. `raPart_validAt_runs` gives inclusion from native threadwise safety. |
| When is a derivation sound? | `Ref.CDerOn.sound_ra_order_runs` takes valid specifications and action effects, I0 and the hypotheses for enabled rules. `RAV.sound_ra_order_runs_std` supplies the heap facts. `sound_ra_order_runs_std_det` also supplies standard effects, laws, order, determinacy and named uniformity. |

The last author theorem still asks for full uniformity if
`fixUnif` is enabled and **total** read-only invariance if
`roInv` is enabled. The second test is on rule membership, even
when the final judgment is partial. Silmaril proves
[standard soundness for derivations](comparisons/ra-erased-runs.md)
without either hypothesis. This does not validate unrestricted
total strengthening of arbitrary true semantic premises.

## Which native conclusions follow?

The [comparison][bridge] identifies all four author constructions
with their independent counterparts by reflexivity. Use
`SSA.RAErasedRuns.triple_of_semInOrder` on the partial region
judgment. Give a closed entry with empty tokens and obligation
`obs(⊤, ∅)`. At every current owned view and compatible frame,
the native scheduler cannot fault. Each nominal exit keeps the
frame and has a representative whose final view extends the
initial one and is current on the part returned by the main thread.
The erased part satisfies the stated postcondition.

Krishnaswami sets out three target statements in §5.2 at
`d92c7ea60350d4e818fe68f39d23bc43f1a14b41`. This revision adds
a plan to the notes. The [second client][targets] checks the
statements using Silmaril's existing native run proofs.

| Input in the plan | Checked client and public theorem |
| --- | --- |
| For each admitted heap, SC pool validity at a reservation containing its support | `pool_target` uses [`ClosedOver.poolTripleV`][native]. The latter works without the support bound. |
| SC validity of a closed region | `region_target` uses the author's section and `RAErasedRuns.run_triple`. |
| A standard partial derivation with both enabled-rule hypotheses | `standard_target` uses the author's `sound_ra_order_runs_std_det`. `standard_any` uses Silmaril's `RAErasedRuns.standard` with neither guard, for **any** RA machine over the standard SC model. |

Silmaril's [simulation invariant](comparisons/closed-over.md#why-the-run-argument-works)
pairs validity in the SC pool with current views on native
resources. It follows steps with fresh binders and checks the
main's return in the final outbox. This establishes the conclusions
without assuming the proposed intermediate invariant.

The [heap client][client] allocates, frees and returns 7. It also
checks the boundary at G1. The strengthened fork/join is valid
under `Ref.raRuns` but fails `raPart`. The partial triple alone
makes no promise of termination. For open RA pools with view
transfers see Silmaril's [RA-R2 comparison](comparisons/ra-open-runs.md).
It uses erased observations and excludes atomic CAS.
See [current coverage](current.md#total-triples-on-runs).

## Source and checks

The [source index](delta-ra-erased-runs.tsv) lists all changes
since [the SC release](krishnaswami-total-runs.md). The RA root
adds one import. Comparison across toolchains matched all 17 types
and four definition values after dependency-name translation.
It retains universes, binder kinds and bound-variable indices.
The theorem bodies are kernel checked separately.

```sh
m=Silmaril.SSA.KrishnaswamiRAErasedRuns.Thms
e=Silmaril.SSA.KrishnaswamiSharedRuns.Std.EqExample.Thms
make check CHECK_TARGETS="+$m +$e"
for t in RAErasedRuns RAEndTargets; do
  lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/$t.lean || exit 1
done
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 1 KrishnaswamiRAErasedRuns
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiRAErasedRuns/Thms.lean
[source]: ../../../Silmaril/SSA/KrishnaswamiRAErasedRuns/RA/SafetyRunsErase/Thms.lean
[defs]: ../../../Silmaril/SSA/KrishnaswamiRAErasedRuns/RA/SafetyRunsErase/Defs.lean
[bridge]: ../../../Silmaril/SSA/KrishnaswamiRAErasedRuns/Compatibility/Thms.lean
[native]: ../../../Silmaril/SSA/Refinement/ClosedOver/Thms.lean
[client]: ../../../tests/ssa/krishnaswami/RAErasedRuns.lean
[targets]: ../../../tests/ssa/krishnaswami/RAEndTargets.lean
