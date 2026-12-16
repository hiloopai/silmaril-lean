# When does fault freedom give SC run validity?

**For a region, it suffices when any return is allowed and the
principal may not stop.** The result assumes W1, which says that
joining resources takes the union of their name supports. It needs
no typing derivation.

[Neel Krishnaswami][notice] distinguishes the two domains in *ssa-v2*,
`notes/concurrent/refinement.md` §§4.11–13. The [Silmaril proof][api]
uses his [region semantics][child] at
`899e2461a94d6d3108c5cbcc73d59fafacb5d69e`. It applies to the
annotated SC pool, including moving observers.

## What to check

Fix the initial names and the owned part. Use the empty principal
stop post throughout. `NoFault.Domain` requires support of the tree
and absence of local faults at every reachable prefix from every
admissible named, fitting start. Assume W1 and equivariance of the
formula interpretation. The thread model supplies the latter.

| In `SSA.Refinement.RunOrder` | Exact test for `Pool.ValidRuns` |
| --- | --- |
| `valid_iff_returns` | For arbitrary trees and return posts, check `NoFault.Domain` and `Outbox.Returns`. At every prefix only the principal may have a result in the outbox. Its value and part must satisfy the post at the names known there. |
| `childStops_iff` | If no path through a fork child reaches a return and the return post is universal, check only `NoFault.Domain`. |
| `region_iff` | For a region at any valuation, the previous test applies automatically. |

The [principal stop test][principal] follows from fault freedom
because the domain includes starts without a run token. The
[child-stop proof][out] rules out results from children, including
detached and nested ones. Children may block or diverge.

## Two counterexamples with different conclusions

- [Returning child](scheduler-adequacy.md#what-goes-wrong-if-a-child-returns)
  uses arbitrary trees. A child **returns** into the outbox. It never
  **stops** to deposit resources, so the annotated parent cannot
  join. The erased scheduler can join. `CTm.den_childStops`
  excludes this tree for every region, including every typed region.
- [Third live thread](intermediate-fault.md) formalizes Krishnaswami’s
  §4.11 example. The child **stops** and deposits an allowed empty
  part. The receiver joins and faults. Validity of the two selected
  threads cannot establish soundness of the intermediate pool.

For comparing two programs see [post transfer](run-order-d5ca7124.md),
[framing and forgetting names](structural-order.md) and
[the fifteen thread axioms](thread-axioms.md).

## Public client

The example derives a triple from the region’s fault-free domain.
It gives no particular result, termination or threadwise safety
guarantee. Save as `Client.lean`.

```lean
module

import Silmaril.SSA.Refinement.RunOrder.ChildStops.Thms

open SSA SSA.Refinement

example {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
    {S : Sig} {I : Guarded.Ref.Model A S W} {T : Guarded.Ref.ThrModel I.toInterpretation}
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (hw : NomSepAlg.W1 A W)
    (r : Guarded.Ref.CTm T Γ ξ l .reg) (γ : I.env Γ) (D : Finset A) (p : Part A W T.Fml)
    (h : NoFault.Domain I.Mt T.sem (fun _ => ∅) D (r.den γ) p) :
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (r.den γ) p :=
  (RunOrder.region_iff hw r γ D p).mpr h

#print axioms RunOrder.region_iff
```

```sh
m=Silmaril.SSA.Refinement.RunOrder.ChildStops.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/Refinement/RunOrder/ChildStops/Thms.lean
[child]: ../../../../Silmaril/SSA/KrishnaswamiGuarded/Conc/ChildStops/Thms.lean
[principal]: ../../../../Silmaril/SSA/Refinement/Reorder/Principal/Thms.lean
[out]: ../../../../Silmaril/SSA/Refinement/SchedulerAdequacy/Prefixes.lean
