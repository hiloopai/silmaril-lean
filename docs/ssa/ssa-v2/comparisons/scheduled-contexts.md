# Scheduler outcomes in typed SC contexts

**On the standard SC heap, a typed context preserves equality on
runs, including possible blocking.** At an allowed start, neither
program can fault. They agree on divergence and every nominal exit.
An inner equation suffices at the hole, even if the context forks
or uses effect transfer.

[Neel Krishnaswami][credit], *ssa-v2*, concurrent theorems P6 and T3,
refinement §§4.6 and 4.13. The [operation specifications and run
equality][release] are his, at `db2bf41d12833a510b8ee1587ae99ffde24d850b`.
The [corollaries][api] combine his congruence and segment bridge with
Silmaril’s [closed scheduler comparison][outcomes].

## Which premise do I have?

| Premise | Use |
| --- | --- |
| Standard inner equation, flag `false` | `inner_std` gives equality in `poolEqR`. Use `observed_ctx_std` with any typed region context. |
| Both regions valid, with the five observations equal at every precondition input | Apply `ceqReg_poolR_iff` from right to left. `plug` gives run equality of the filled region or label. For a region, `eq_of_poolR` compares the scheduler outcomes. |
| Refinement expressed by `r ⊕ s = s` in `poolR` | `subset_of_choice` gives inclusion for `r` and `s` at each allowed start. `plug` gives equality of `C[r ⊕ s]` and `C[s]`. This alone does not move the choice outside the context. |

The open comparison records ends, reachable observer states, autonomous
divergence, infinite marked interaction and joint deadlock at the same
observer endpoint. The closed scheduler starts with an owned heap and
empty thread tokens. The obligation may be any one allowed by the
precondition. The heap frame is arbitrary. The observation set
distinguishes blocking from divergence and imposes no fairness.

## Limits

* `plug` works over any designated SC model with local, equivariant
  actions that invent no names and the support law W1. The context
  uses a lift of valid ordinary specifications, valid action effects
  and input axioms that give typed segment equality whenever both
  sides are valid. Only safety of its other subterms is needed.
  The theorem imposes no soundness requirement on outer equations
  in the context’s rule set.
* `of_teq` and the scheduler conclusions also use I0. Every defined
  base action must have a possible response. Without I0 a scheduler
  can select an empty response set while a sibling can still step.
  [The exact alternative][outcomes] tests those starts separately.
* A [four-observation outer equation][det] can change joint deadlock.
  [Exchanging two acquisitions][guard] at half shares is a typed
  counterexample. A [recursive tree with holes][holes] has a different
  typing certificate. Its original order theorem uses four observations.

## Public client

Save as `Client.lean`. The standard interpretation discharges the
machine and axiom hypotheses. The equation and the context can use
different rule sets.

```lean
module
import Silmaril.SSA.Refinement.ScheduledContexts.Thms

namespace SSA
open Designated Designated.Ref Designated.SC Designated.SC.Std
open Nom SepAlg Refinement.ClosedOutcomes Refinement.ScheduledContexts
open _root_.SSA.Std (sigD16)
open scoped Pointwise ProdAlg

-- A rule set for the equation and an independent rule set for the context.
example {A : Type} [DecidableEq A] [Infinite A]
    {R U : Bool → SSA.Ref.CRuleD16 → Prop} {Γ Δ : Ctx sigD16} {ξ : Comp Γ} {η : Comp Δ}
    {l k : sigD16.LTy} {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Δ k}
    {P : CAssn (thr A) Γ} {Q : CAssn (thr A) Δ}
    {r s : CTm (thr A) Γ ξ l .reg} {C : CCtx (thr A) Γ ξ l Δ η k .reg}
    (e : Specified.Ref.CDerOn (specs A).lift (eff A) (ax A) R (.eqReg false L r s P))
    (hc : Specified.Ref.CCtxDer (specs A).lift (eff A) (ax A) U L P (.reg K C Q))
    (γ : (model A).env Δ) {h f w : Heap A} {o : Obs}
    (hp : (((h, emp), o) : LPart A (Heap A) (thr A).Fml) ∈ Q.sat γ) (hj : Join h f w) :
    .fault ∉ observed (model A).Mt ((C.plug r).den γ) w ∧
      observed (model A).Mt ((C.plug r).den γ) w = observed (model A).Mt ((C.plug s).den γ) w :=
  observed_ctx_std (inner_std e) hc γ hp hj

#print axioms Refinement.ScheduledContexts.observed_ctx_std
#print axioms Refinement.ScheduledContexts.inner_std
#print axioms Refinement.ScheduledContexts.subset_of_choice

end SSA
```

```sh
m=Silmaril.SSA.Refinement.ScheduledContexts.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$m"
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[release]: ../krishnaswami-op-specs.md
[api]: ../../../../Silmaril/SSA/Refinement/ScheduledContexts/Thms.lean
[outcomes]: closed-outcomes.md#what-transfers
[det]: outer-equations.md
[guard]: guarded-equations.md#boundaries
[holes]: ../../guides/ssa-pool-contexts.md
