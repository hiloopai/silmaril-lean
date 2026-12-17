# Concurrent semantics under a change of signature

In **Neel Krishnaswami**’s *ssa-v2*, `notes/concurrent/model.md` §5.14
and `theorems.md` §6.6 ask how judgments behave when a language is
interpreted in another signature. See the [source credits][notice],
[designated models](../krishnaswami-designations.md) and
[guarded calculus at e12336bd](../krishnaswami-stage-ops.md).
The proofs indexed here are new Silmaril work. They use the
[same reduct and annotated term map as X1](../signature-transport.md).

**SC observations agree in both directions.** Fix a target model and
interpret the source by restriction. The map may identify sorts and
opcodes. It must preserve operation types, the distinguished choice
operation and the location, thread and lock sorts. The states, atoms,
formulas, levels and meanings of formulas on resource parts stay fixed.

The [release/acquire comparison](ra-restriction.md) restricts a machine with views and allows the same contractions.
The [revised law table](run-restriction.md) supports derivation transport, satisfaction and refinement for the order on runs.

## Which theorem to use

Names below are in `SSA.SignatureRestriction`. Use
[the public import][api] or the linked topic headers.

| Question | Checked result |
| --- | --- |
| X0, does denotation commute? | [`den`][den] gives equality of trees after relabelling actions and identifying the nominal exit carriers. It is pointwise for labels. The proof includes both recursive label bodies, ghost observations, fork and all handle and lock operations. |
| X2, which machine and model laws? | [`fullMachine`, `threadMachine`, `observable`][model] identify both ghost machines and the observation policy. The reduct inherits equivariance, no invention of names and locality. The resource algebra and its W1 law are unchanged. |
| X2, which operation promises? | [`specification_valid`][spec] pulls back a target contract with a mapped ghost sort. [`spec_valid`, `actValid`][contracts] also handle independent ghost sorts and effect algebras under the tests below. |
| X2, which equations? | [`innerSat_iff`, `innerSat`][logic] characterize satisfaction of the inner laws and transfer it from a target satisfying the images of the user axioms. |
| X3, how to use the restricted model? | [`valid_in_reduct`][logic] instantiates guarded T1 with lifted specifications. It proves safety and the standard effect clause in the reduct, and safety of the translated judgment. Use [`valid_of_innerSat`][logic] to admit both inner equation-to-effect rules as well. |
| X4, which typed judgments? | [`judgment_safe_iff`, `validRegT_iff`, `validLabT_iff`, `eqReg_iff`, `eqLab_iff`, `refinement_iff`, `eqRegR_iff`, `eqLabR_iff`][sc] cover both safety modes, ordinary pool equations, refinement by designated choice and equations on runs. Use `poolLeAt_iff` for the observation order alone. |
| X4, what does the scheduler see? | [`scheduled_reg`, `scheduled_lab`][execution] compare exits, faults, divergence, blocking and `out` at every input and state. The machine must be equivariant. Neither a safe input nor a typing derivation is required. |

## Conditions on contracts

The [general contract test][test] picks a target ghost for each source
argument, ghost and owned state satisfying the source precondition.
The target precondition must hold there. Each target post entails the
source post at the corresponding reply. Require equal **unions** of
the names of argument, ghost and owned state, and target freshness
whenever promised by the source. This suffices for every frame,
including the nonempty outcome set and the private-name and support
bounds of `Spec.Valid`. No global inverse on ghost values is needed.

For `CEffAlg.ActValid`, each promised read-only or deterministic
action needs a target call of its image opcode with that predicate.
`reports_of_bound` derives this test when the target action grade is
below the image grade. [Derivability](action-grade-bound.md) has
additional rule-selection conditions. The [permission example][example]
shows why the frozen sequential reduct alone is insufficient. Its default
allows even a family forbidden by the target.

## Inner equations and soundness

For the guarded calculus, an inner equation (flag `false`) can justify
a change of effect. Krishnaswami’s [soundness theorem][sound] uses
**equality at the type** for these equations. Pool agreement alone
does not supply this premise.

1. [`segment` and `segment_back`][segment] compare the first segments
   beside the same named environment. A matched exit keeps the private
   names, environment moves, final part and observer state in each
   simulation. The two sides of an equation may allocate different
   private names. The joint known set and the freshness test for their
   difference are unchanged.
2. [`teq_iff`][segment] iterates this comparison by coinduction.
   Returns carry the same value. At a thread node its kind and
   argument reflect, and `Gives` determines the next known set and
   part for every continuation, including the child. This uses
   bijective replies, no invention and W1. It needs support of both
   original roots for reflection. [`teqAt_iff`, `innerReg_iff` and
   `innerLab_iff`][sc] discharge the support test for typed programs.
3. [`innerSat_iff`][logic] gives a necessary and sufficient test for
   the inner law table with standard SC effects. Whenever both
   translated sides of a source axiom are valid, they must agree
   at the translated type. Built-in inner laws follow in the reduct.
   `innerSat` derives the test from the axiom inclusion used by X1
   and satisfaction of the target inner laws.

`valid_of_innerSat` needs that test only when the inner law rule is
enabled. It proves the full typing meaning in the reduct and the
safety of the image, even with both equation-to-effect rules. The
older `valid_in_reduct` skips the axiom test when those rules are
disabled. For the **truth of outer equations**, check the separate
outer law, determinism and uniformity premises where required by
`CDerOn.sem_pool`. See also [equations on runs](../krishnaswami-pool-laws-r.md).

## Using the strict X1 restriction

For a target family of lifted SC specifications, take the
[restriction certificate and ghost sorts](../signature-restriction.md)
from X1. [`strict_lift`][strict] identifies its annotated family with
the lift of `strictSpecs`. The sequential axiom slot is unused.
X1 pulls back concurrent region axioms separately. `strict_valid`
and `strict_actValid` discharge the contract and generator tests
from their target counterparts.

Pass a **source derivation** to [`strict_typing` or `strict_sem`][strict].
Both assume the SC model laws, valid target specifications and generators,
and target inner law satisfaction if enabled. `strict_typing` proves
validity, including effects, **in both models**. For full equations,
`strict_sem` checks the enabled outer law, determinism and uniformity
obligations **only in the target**. Set `runs` to `true` for the
order that tests joint deadlock. The proof transports the derivation
by X1 and reflects its equation by X4. It does not assert that all
semantic premises of all possible outer laws transfer.

The [standard heap client][strictclient] derives the first-projection
equation for a pair of exit labels at both flags and for both orders.
Only the stoup, pair, projection and product beta rules are enabled.

## Why reflection works

* In an [open pool][pool] only the live trees change. Steps keep the
  thread id, frame and both name sets. Observer moves keep their labels.
  [Terminated pools][order] have no live trees, so their equality
  reflects even if two action nodes have the same image. Both
  simulations preserve marked infinite runs.
* For arbitrary trees, [safety][safety], [ordinal stages][total] and
  [run order][runs] reflect precisely when the original roots are
  supported by the known names. The typed judgments supply this from
  the environment and label argument. Run order also tests joint
  deadlock and faults against local frames.
* [`root_support_matters`][example] uses a raw fork on the standard heap.
  The child stops. The parent picks an opcode by comparing the new
  thread id to atom zero. Swapping zero and one changes the original
  tree. Merging the opcodes makes the test invisible. At the empty
  known set the image satisfies equality at the type with itself
  while the original fails the support clause of safety. The [client][client]
  proves safety of the original with zero known.
* In the [closed scheduler][closed], a particular target step lifts
  with the same new names **iff** they avoid the source state's support.
  Krishnaswami's fresh-run lemmas let the [scheduler proof][scheduler]
  choose representatives avoiding that support. Exits agree as nominal
  outcomes. Blocking is separate from `out`, and faults do not mask
  the other three equivalences.
* The [institution corridor][institution] takes supported comparisons
  forward and machines backward. It uses the existing `Room` with
  all machines as a discrete category. `restrict_comp`, `relabel_comp`
  and `corridor_comp` prove composition at the action-signature level,
  with corresponding identity laws. Equivariant, bijective reply maps
  suffice here and follow from typing for the designated maps.

The comparison concerns the **image programs in a fixed target and its
reduct**. It does not infer validity of arbitrary target axioms, equate
specifications on different resource models, or compare SC with RA.
For example, proving that an [unlock CAS must succeed](guard-transfer.md)
in RA requires an argument about the owner's view of the lock history.
Renaming operations in an SC model supplies no such history.

## Reproduce

The [client][client] merges two different coin opcodes into the standard
heap's choice operation. It checks the valid triple, equality of pools
and scheduler outcomes, and contracts with a unit or a two-valued ghost.
It also validates a nonempty family of inner axioms equating regions
with syntactically identical images, for every source effect algebra.

```lean
module
import Silmaril.SSA.SignatureRestriction.Thms

open SSA SSA.SignatureRestriction SSA.SignatureRestriction.Coins
open scoped SSA.ProdAlg

example : coin false ≠ coin true := different
example : Designated.SC.PoolEqAt (coin false) (coin true) .emp := coins_equal
example : Designated.SC.TEqAt exits (coin false) (coin true) .emp := coins_inner
example (k : Bool) : (Coins.spec k).Valid False := coin_contract k
```

```sh
lake build --wfail +Silmaril.SSA.SignatureRestriction.Thms +Silmaril.SSA.KrishnaswamiDesignations.Std.Eff.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/signature-restriction/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/signature-restriction/Strict.lean
lake env lean -DwarningAsError=true tests/ssa/signature-restriction/Audit.lean
lake env leanchecker --fresh Silmaril.SSA.SignatureRestriction.Thms
make check CHECK_TARGETS=+Silmaril.SSA.SignatureRestriction.Thms
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/SignatureRestriction/Thms.lean
[client]: ../../../../tests/ssa/signature-restriction/Client.lean
[den]: ../../../../Silmaril/SSA/SignatureRestriction/Den/Thms.lean
[model]: ../../../../Silmaril/SSA/SignatureRestriction/Model/Thms.lean
[spec]: ../../../../Silmaril/SSA/SignatureRestriction/Specification/Thms.lean
[contracts]: ../../../../Silmaril/SSA/SignatureRestriction/Contracts/Thms.lean
[logic]: ../../../../Silmaril/SSA/SignatureRestriction/Logic/Thms.lean
[sc]: ../../../../Silmaril/SSA/SignatureRestriction/SC/Thms.lean
[execution]: ../../../../Silmaril/SSA/SignatureRestriction/Execution/Thms.lean
[example]: ../../../../Silmaril/SSA/SignatureRestriction/Example/Thms.lean
[pool]: ../../../../Silmaril/SSA/SignatureRestriction/Pool/Thms.lean
[order]: ../../../../Silmaril/SSA/SignatureRestriction/Order/Thms.lean
[safety]: ../../../../Silmaril/SSA/SignatureRestriction/Safety/Thms.lean
[total]: ../../../../Silmaril/SSA/SignatureRestriction/Total/Thms.lean
[runs]: ../../../../Silmaril/SSA/SignatureRestriction/Runs/Thms.lean
[closed]: ../../../../Silmaril/SSA/SignatureRestriction/Closed/Thms.lean
[scheduler]: ../../../../Silmaril/SSA/SignatureRestriction/Scheduler/Thms.lean
[institution]: ../../../../Silmaril/SSA/SignatureRestriction/Institution/Thms.lean
[test]: ../../../../Silmaril/SSA/SignatureRestriction/Contracts/Defs.lean
[sound]: ../../../../Silmaril/SSA/KrishnaswamiStageOps/Conc/EqTEqSound/Thms.lean
[segment]: ../../../../Silmaril/SSA/SignatureRestriction/Segment/Thms.lean
[strict]: ../../../../Silmaril/SSA/SignatureRestriction/Strict/Thms.lean
[strictclient]: ../../../../tests/ssa/signature-restriction/Strict.lean
