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

The RA conclusion uses Krishnaswami’s adequacy theorem separately over
each signature after transferring the pool comparison. It does not infer
open comparison from closed observations. For direct RA scheduler and
safety naturality, including contractions and private names, see
[the viewed machine](ra-restriction.md). The context theorem uses
ordinary outputs and makes no claim about RA `out⁺`.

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
