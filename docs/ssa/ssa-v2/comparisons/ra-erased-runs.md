# Partial RA safety by erasing histories

**Neel Krishnaswami’s RA-R1 interpretation supports partial read-only
strengthening and one-way effect subsumption.** For an admitted main
thread it also gives a fault-free run guarantee on the actual
non-atomic release–acquire machine, with an unchanged idle frame and
a current view on the returned part.

[**Neel Krishnaswami**][credit], *ssa-v2*, `notes/concurrent/total-runs.md`,
P5 (RA-R1) at `d074be4b`. This is a separate question from P5 on
[closed SC scheduling](krishnaswami-closed-contexts.md). The comparison
uses his `lean/SSA/RA/SafetyInst.lean` and the
[inductive effects and soundness theorem](../krishnaswami-det-runs.md)
at `4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1`.
The new interpretation, rule analysis and operational consequences are
independent Silmaril work. The original relations remain available.

For the two lower closures in §10.8, see
[native RA total correctness](native-ra-total.md). That independent
extension gives termination and deadlock exclusion for closed programs.

## What changes in partial mode?

[Import][api] `Silmaril.SSA.RAErasedRuns.Thms`. In `SSA.RAErasedRuns`
take any `R : RAV.Over I.Mt Mem`. [`raRuns R T`][defs] retains the
native view, history, tokens and obligation. The view must be current
on the owned memory. The known names must cover the view and the part.
Safety of this holding is SC validity on runs of its erasure.
The lift in `raSectRuns` represents **every** SC part at a current
view within the same name bound.

| Question | API and conditions |
| --- | --- |
| Which judgments hold? | `validAt_iff`, `region_iff`, `label_iff` characterize partial validity. [`safe_iff` and `sem_iff`][judgment] cover both modes, effects and both equation flags. Equations retain the selected SC relation. |
| May a program be replaced? | `sub_leRet`, `region_of_le`, `label_of_le` transfer partial safety and run effects from a program to one below it in SC pool order. The replacement needs no separate typing premise. |
| May a read-only region retain an invariant? | `partial_inv` allows any lockset-free invariant. `total_inv_iff` leaves exactly the original SC obligation. `not_total_inv` refutes that universal total premise on the standard heap with natural-number names. |
| Which rules are sound? | `sound` instantiates the general order theorem with valid specifications and action effects, I0 and the enabled equality, choice, uniformity and total-invariance premises. `standard` covers every standard derivation with all rules enabled. On arbitrary standard semantic premises, `typing_step` requires first-segment restoration only for **total** read-only strengthening. |
| Is this native threadwise safety? | `of_native` gives inclusion. `g1` refutes the partial converse. Total safety is unchanged. |

## What does the actual scheduler guarantee?

Start with the precondition on an SC part `((w, emp), o)`. The main
has no initial thread or lock handles. Choose any history with
`R.CurAt V w m`. No bound on the names of the view or frame is
needed here. The proof extracts SC validity using the lift, then applies
[closed RA adequacy](closed-over-plus.md) at the **given** history.

* `closed` excludes every reachable RA fault and identifies the erased
  nominal exits, possible divergence and possible deadlock with SC.
  It needs no I0 premise.
* `triple` gives the framed `PoolTripleV`. `run_triple` uses the
  closed-region exit assertion and the initial obligation at infinity.
  The main may return only part of the final owned memory.
* For a particular exit use [`ClosedOver.exits_frame`][frame] with
  `runs`. Even the raw exit contains the idle frame. In a representative
  fresh for any given finite set, the final view extends the initial one
  and is current on the main part satisfying the erased post.

The [client][client] transfers the serial effects to Krishnaswami’s G1
fork/join, then preserves the zero-cell invariant. The only erased
outcome is unit with the entire original heap. Every raw exit keeps the
frame, and the returned main part erases to the zero cell. Native
threadwise safety also tests a join returning a cell containing one,
so it rejects this strengthened contract. See the [original G1 analysis](total-invariant-on-runs.md).

See [open RA pools](ra-open-runs.md) for the RA-R2 comparison. Neither result interprets
atomic actions. Partial mode alone promises neither termination nor
freedom from deadlock.

```lean
module
import Silmaril.SSA.RAErasedRuns.Thms

open SSA SSA.Designated.Ref SSA.RunEffects.TotalInvariant

example : (RAErasedRuns.raRuns (RAV.overT ℕ) T).ValidReg target parallel start ∧
    ¬ (raPart (RAV.overT ℕ) T).ValidReg target parallel start :=
  RAErasedRuns.g1 (RAV.overT ℕ)
```

```sh
m=Silmaril.SSA.RAErasedRuns.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.RunCong.Closed.Examples.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/ra-erased-runs/Client.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RAErasedRuns
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[defs]: ../../../../Silmaril/SSA/RAErasedRuns/Defs.lean
[judgment]: ../../../../Silmaril/SSA/RAErasedRuns/Judgment/Thms.lean
[api]: ../../../../Silmaril/SSA/RAErasedRuns/Thms.lean
[frame]: ../../../../Silmaril/SSA/Refinement/ClosedOver/Thms.lean
[client]: ../../../../tests/ssa/ra-erased-runs/Client.lean
