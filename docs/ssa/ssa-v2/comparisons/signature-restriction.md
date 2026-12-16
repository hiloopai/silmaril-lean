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

## Which theorem to use

Names below are in `SSA.SignatureRestriction`. Use
[the public import][api] or the linked topic headers.

| Question | Checked result |
| --- | --- |
| X0, does denotation commute? | [`den`][den] gives equality of trees after relabelling actions and identifying the nominal exit carriers. It is pointwise for labels. The proof includes both recursive label bodies, ghost observations, fork and all handle and lock operations. |
| X2, which machine and model laws? | [`fullMachine`, `threadMachine`, `observable`][model] identify both ghost machines and the observation policy. The reduct inherits equivariance, no invention of names and locality. The resource algebra and its W1 law are unchanged. |
| X2, which operation promises? | [`specification_valid`][spec] pulls back a target contract with a mapped ghost sort. [`spec_valid`, `actValid`][contracts] also handle independent ghost sorts and effect algebras under the tests below. |
| X3, how to use the restricted model? | [`valid_in_reduct`][logic] instantiates guarded T1 with lifted specifications. It proves safety and the standard effect clause in the reduct, and safety of the translated judgment. This instance excludes the two inner equation-to-effect rules. |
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
An axiom whose image holds for the target pool relation holds for the
source by `eqReg_iff` or `eqRegR_iff`. This argument by itself does not
validate every rule in a logic.

## Reproduce

The [client][client] merges two different coin opcodes into the standard
heap's choice operation. It checks the valid triple, equality of pools
and scheduler outcomes, and contracts with a unit or a two-valued ghost.

```lean
module
import Silmaril.SSA.SignatureRestriction.Thms

open SSA SSA.SignatureRestriction SSA.SignatureRestriction.Coins
open scoped SSA.ProdAlg

example : coin false ≠ coin true := different
example : Designated.SC.PoolEqAt (coin false) (coin true) .emp := coins_equal
example (k : Bool) : (Coins.spec k).Valid False := coin_contract k
```

```sh
lake build --wfail +Silmaril.SSA.SignatureRestriction.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/signature-restriction/Client.lean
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
