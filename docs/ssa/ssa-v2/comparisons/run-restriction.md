# Signature maps for the order on runs

**Neel Krishnaswami** designed *ssa-v2* and proved soundness and adequacy
for the [revised calculus](../krishnaswami-run-order.md) at
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See his
[notice and source credits][notice], `notes/concurrent/model.md` §5.14,
`theorems.md` §6.6 (X0–X4), `signature-proposal.md` §1.4 and
`refinement.md` §4.14. The signature comparisons below are new Silmaril proofs.

**An outer equation can now use the law rule and still transfer to the
standard run model.** The terms, annotations and judgments are unchanged.
Both versions of `CDerOn` have 112 constructors. The revised `CLaw`
has 20, including 14 thread and lock laws. The historical table has 21.
Importing the new results leaves [historical transport](../signature-transport.md),
`Sat` and the two orders in [historical soundness](signature-restriction.md) intact.
[TwoLocks.separates][swap] shows why the choice of table matters even
when the semantic equality stays fixed.

## Proof index

Take a designated signature map into a model and its thread interpretation.
Keep choice, location, thread and lock designations and operation types.
Sorts and opcodes may merge. See [the restriction certificate](../signature-restriction.md).
Names beginning with `Revised` belong to `SSA.SignatureRestriction`.

| Question | Public API and hypotheses |
| --- | --- |
| X0, meaning of an image term | [`den`](signature-restriction.md) still applies to regions and labels. Suspended trees are relabelled and exit carriers identified. |
| X1, revised derivations | [`SignatureTransport.LogicMap.transportRun`][map] preserves all flags and the rule set. `Grades.lawRun` maps the premises of the revised table. `Restriction.transportRun` uses literal restriction of specs, grades and axioms and a preimage for each required ghost sort. The general map keeps the [contract and grade conditions](../signature-transport.md). |
| X2, satisfaction | [`Revised.innerSat_iff`, `outerSat_iff`, `outerSat`][laws] use equivariance, no invention, W1 and locality. Test the images of source axioms on valid endpoints. The inner test is equality at the type. The outer test is pool equality on runs and uses (I0) **only on the source**. Source and target effect algebras may be unrelated. |
| X3, derivation in the strict restriction | [`Revised.strict_typing`, `strict_sem`][strict] give both judgments their meaning. Require valid target specifications and action grades, and satisfaction of enabled inner laws. Full soundness also checks the enabled outer laws, determinacy and unrestricted uniformity in the target. No separate (I0) or acquisition-swap premise. |
| X4, order and equations | [`poolLeAtR_iff`][sc] compares the five tests, including possible joint deadlock, without typing or (I0). [`Revised.refinement_iff`][laws] compares the two choice equations. With source (I0), `refinement_test` identifies the target equation with validity of both source endpoints and the source order. The region and label equality tests `eqRegR_iff` and `eqLabR_iff` are unchanged. |
| RA contexts in both languages | [`Revised.ra_contexts`][ctx] takes source validity of both regions and source run equality. A target overlay and a nonempty formula type suffice for ordinary RA contextual equality in both languages, including target contexts using additional instructions. |

The last row uses Krishnaswami’s ordinary RA adequacy theorem separately
over each signature. For [deadlock-sensitive RA outcomes and contexts](ra-restriction.md#observing-deadlock)
the hypotheses depend on whether one compares a pool with its image
or two different programs. Neither result infers open order from closed tests.

For an application of X4’s five tests within one signature, see
[external cuts and nonblocking](external-cuts.md). An individual wait
can occur even in a region that never exhibits joint deadlock.

## Open programs with several holes

The [B7 names](../krishnaswami-pool-orders.md) `SSA.PoolOrders.SC.PoolLeAt`
and `PoolEqAt` denote the five-clause order and its symmetric part. The
older `SSA.Designated.SC` names for these end in `R`. For a family of
holes, both releases use `Pool.Fill.LeR` and `EquivR`.

Import [`RunOrder.Holes.Thms`][holes]. Keep each hole’s argument and
exit types, precondition and postcondition. `Holes.map` changes the
instructions in each filling tree by an action map with bijective replies.
`map_id` and `map_comp` give literal equality of the families.

- `Holes.has_iff` characterizes typing in the restricted machine by
  typing of the image **and** support of the original family by the
  specified names. A contraction can hide dependence on a name.
- `Holes.le_iff` and `equiv_iff` preserve and reflect the open tests
  for supported families, without requiring stage 1 typing. The hole
  arguments and known names supply the support needed at each tree.
- `Holes.target_le` substitutes two typed, ordered families into **any**
  safe target context. It uses W1, persistence, equivariance, no invention,
  equivariant formula semantics and a monotone stop post. The conclusion
  is open run order, including where the whole pool and its observer
  are stuck. It needs no (I0).

## Transport from semantics alone

The second route in Krishnaswami’s `theorems.md` §6.6 starts with the
**meaning of the source judgment**. Use [`Revised.sem`][meaning] with
equality at the type for inner equations and the run order for outer
equations. For just the two typing modes use `Revised.valid`.
Require the same four SC model laws as above. Every effect predicate
promised by an image grade must already be promised by the source grade.
This direction uses no target derivation, operation contract or law table.

* On [supported first segments][seg], `psiNb` transfers completion
  beside the same named observer, `psiRo` transfers agreement with
  bottom or a return, and `psiDet` maps the unique bound outcome.
  Even if two suspended continuations merge, the image of one outcome
  is still unique. The target machine must be equivariant and invent
  no names, the separation algebra must satisfy W1, and replies must
  map bijectively.
* `segEnd_back` recovers an end with the same known names and part.
  [`piSafe`][pi] uses this fact at every thread node, for any
  segment predicates with the forward implication on supported cuts.
  [`effAt`, `effReg`, `effLab`][effects] apply it to the standard
  effects at typed exits.

This gives a second way to pull **satisfaction** back from a target.
Choose according to what is known about the model and the grades.

| Available evidence | Result |
| --- | --- |
| Source (I0), arbitrary effects | `Revised.outerSat_iff` tests just the images of user axioms. |
| Target satisfaction, axiom inclusion and a `Grades` map with the semantic bound above | [`Revised.outerSat_of_grades`][meaning] needs no (I0). The map takes the law and its valid typing premises forward, then X4 reflects the equation. |
| Literal restriction of effects and axioms | [`Revised.strict_outerSat`][meaning] needs only target satisfaction in addition to the model laws. Under this premise the historical table holds on runs in the reduct **iff** the reduct passes `ValidSwaps`. Use `historical_iff_swaps` or `strict_historical` if the target satisfies the historical table. |
| Target `DetSound` for equality on runs | [`Revised.detSound`][meaning] pulls back this condition without an effect algebra or (I0). See [outer determinacy](run-determinacy.md) for a way to establish it. |

The [effect client][effclient] proves that the two-coin restriction
satisfies the revised table but fails the historical one. It reuses
the two-lock witness. It also drops read-only and determinacy promises,
retaining nonblocking. No `Grades` map can do this on every grade
because it must preserve the unit. Semantic transport still applies.
These results give a forward implication for effects and leave the
separate unrestricted uniformity condition unchanged.

## Example

The [lock client][client] derives creation followed by destruction of a
fresh lock equal to an immediate return. Only the stoup, application,
creation, destruction and outer law rules are enabled. It transports
the derivation, proves run equality and applies RA adequacy on both sides.

Here the same contraction pulls back the **whole** revised outer law
table for any source effects. `not_blocked_iff` tests the images of
source actions with their mapped arguments. It excludes `some ∅` but
allows faults. It makes no demand on target actions outside the image.

```lean
module
import Silmaril.SSA.SignatureRestriction.RunOrder.Laws.Thms
import Silmaril.SSA.SignatureRestriction.Example.Thms
import Silmaril.SSA.KrishnaswamiRunOrder.Compatibility.Standard.Thms

open SSA SSA.Designated.Ref SSA.Designated.SC
open SSA.SignatureRestriction SSA.SignatureRestriction.Coins
open scoped SSA.ProdAlg

local notation "p" => restriction (B := baseDes) merge heap rfl rfl
local notation "e" => equivariant (B := baseDes) merge heap rfl rfl SSA.Std.equivariantD16
local notation "i" => noInvent (B := baseDes) merge heap rfl rfl SSA.Std.noInventD16
local notation "l" => localActions (B := baseDes) merge heap rfl rfl SSA.Std.localActD16

example (E : CEffAlg thr) :
    (EqSem.poolR thr e i Heap.w1 l).SatRun (EffSem.std e i Heap.w1 l) E
      ((p).axioms (N := thrDes) std (Designated.SC.Std.ax ℕ)) true := by
  have nb := (Revised.not_blocked_iff p).mpr (fun _ w => Designated.SC.Std.not_blocked _ w)
  intro Γ ξ k J r u H hl hr hu
  exact Revised.outerSat (N := thrDes) (E := E) (Ay := Designated.SC.Std.ax ℕ) p std SSA.Std.equivariantD16 SSA.Std.noInventD16
    Heap.w1 SSA.Std.localActD16 nb (fun h => h) RunOrder.SC.Std.sat_poolEq_proved hl hr hu
```

```sh
make check CHECK_TARGETS='+Silmaril.SSA.SignatureRestriction.Thms +Silmaril.SSA.SignatureTransport.Thms +Silmaril.SSA.KrishnaswamiRunOrder.Compatibility.Standard.Thms'
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/signature-restriction/RunOrder.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/signature-restriction/Effects.lean
lake env lean -DwarningAsError=true tests/ssa/signature-restriction/Audit.lean
lake env lean -DwarningAsError=true tests/ssa/signature-transport/Audit.lean
lake env leanchecker --fresh Silmaril.SSA.SignatureRestriction.Thms
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[swap]: ../../../../Silmaril/SSA/KrishnaswamiRunOrder/Compatibility/Standard/Thms.lean
[map]: ../../../../Silmaril/SSA/SignatureTransport/RunOrder/Thms.lean
[laws]: ../../../../Silmaril/SSA/SignatureRestriction/RunOrder/Laws/Thms.lean
[strict]: ../../../../Silmaril/SSA/SignatureRestriction/RunOrder/Strict/Thms.lean
[sc]: ../../../../Silmaril/SSA/SignatureRestriction/SC/Thms.lean
[ctx]: ../../../../Silmaril/SSA/SignatureRestriction/RunOrder/Contexts/Thms.lean
[client]: ../../../../tests/ssa/signature-restriction/RunOrder.lean
[meaning]: ../../../../Silmaril/SSA/SignatureRestriction/RunOrder/Meaning/Thms.lean
[seg]: ../../../../Silmaril/SSA/SignatureRestriction/Effects/Segment/Thms.lean
[pi]: ../../../../Silmaril/SSA/SignatureRestriction/Effects/Safety/Thms.lean
[effects]: ../../../../Silmaril/SSA/SignatureRestriction/Effects/Typed/Thms.lean
[effclient]: ../../../../tests/ssa/signature-restriction/Effects.lean
[holes]: ../../../../Silmaril/SSA/SignatureRestriction/RunOrder/Holes/Thms.lean
