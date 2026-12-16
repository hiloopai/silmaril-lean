# Neel Krishnaswami’s SSA calculus at b387723

**Neel Krishnaswami** wrote the new laws and their proofs in *ssa-v2*,
`b38772309c535fd1b8fd0c80639f50b3617641aa`. Silmaril publishes this
adaptation with his permission. The [notice](../../../NOTICES/KrishnaswamiSSA/README.md)
covers the original pin `80df7eaef18731316a51ccf036a32b6eb662b033`.
This extension uses the terms, rules and models of the
[418a92e calculus](ssa-krishnaswami-dec16.md). Both earlier imports stay valid.

## All fifteen thread and lock laws

At `418a92e`, the pool theorem for fork-first was available but
the term-level fields `forkFirst` and `forkPast` were still open.
Krishnaswami proved the fork-past pool theorem at `8acdeb8` and
both fields at `7887549`. The new proofs inhabit the **same**
`SSA.Ref.PoolThreadLawsD16` record. The result concerns L2 in
`notes/concurrent/theorems.md` and §4.12 of
`notes/concurrent/equations.md` for the later rules.

The paths below are relative to `lean/SSA/`. Names are in `SSA`.

| Topic | Public result and hypotheses |
| --- | --- |
| Thread/PoolShows | `Pool.ShLeB387 M sem E G s t` compares finite observations up to permutations fixing `G` and preserves infinite runs. Fixing `G` independently of either state allows transitivity without an inclusion of known-name sets. |
| Thread/PoolLawForkFirst, [PoolLawForkPast](../../../Silmaril/SSA/KrishnaswamiB387/Thread/PoolLawForkPast/Thms.lean) | `Pool.EquivSRev.fork_past` moves a fork across the parent’s local prefix. The prefix must be total on the retained part of **every** admissible split. Both trees must be return-safe. Uses W1, equivariance of actions and formulas, persistence and no invention of names. |
| Conc/Local, [Thread/PoolLawGoals](../../../Silmaril/SSA/KrishnaswamiB387/Thread/PoolLawGoals/Thms.lean) | `Ref.CTmD16.den_local_reg` supplies locality. `Ref.poolLaw_forkFirst` needs totality of the local child with a pure fact entailed by the precondition. `Ref.poolLaw_forkPast` needs totality of the local parent prefix on its own part. Both need validity of both sides. |
| [Std/EqPoolThr](../../../Silmaril/SSA/KrishnaswamiB387/Std/EqPoolThr/Thms.lean) | `Ref.poolThreadLaws` assumes W1, machine equivariance, no invention and local actions. `Std.poolThreadLaws_std` supplies all four. `Std.sat_poolEq_proved` validates the laws. `Std.CEqD16.out_ctx_std` gives equal outcomes and excludes faults in typed contexts. |

### New Silmaril consequences

[Compatibility/Contexts](../../../Silmaril/SSA/KrishnaswamiB387/Compatibility/Contexts/Thms.lean)
proves `Pool.ShLeB387.iff_shLe` at `G = s.1`.
`RAV.ctxEq_thr_std` combines the standard law record with the
release-acquire (RA) comparison of erased observations. Outer
`det` and `fixUnif` still need evidence when enabled. Disabling
just those two outer rules suffices for **either** flag. The
inner rules and outer thread and lock laws may all be enabled.

```lean
module
import Silmaril.SSA.KrishnaswamiB387.Compatibility.Contexts.Thms

open SSA

example : Ref.PoolThreadLawsD16 (Std.thrD16 ℤ) (Std.effSemD16 ℤ) (Std.effD16 ℤ) :=
  Std.poolThreadLaws_std

#check Pool.EquivSRev.fork_past
#check RAV.ctxEq_std_of_noDet_noFixUnif
```

## Which RA observations survive?

These changes correspond to `notes/concurrent/ra/{README,proofs}.md`.
Names in this table are in `SSA.RAV`. The headers implement the
machine of ordinary exclusive locations. A successful write replaces
the location’s history with a singleton at a later timestamp.

| Claim and topics under `lean/SSA/RA/` | Statement and limits |
| --- | --- |
| RA-S, RA-T1′ · Can, Inv, CurStep, Forward, SchedNom, [Closed](../../../Silmaril/SSA/KrishnaswamiB387/RA/Closed/Thms.lean) | For a closed return-safe tree starting current on its owned part, `safeRet_exits_sub` keeps the **original history frame** at every actual exit. `safeRet_exits_frame` also produces a run with the same nominal outcome whose bound names avoid any given finite set. |
| RA-T1′ · [PoolAdequacy](../../../Silmaril/SSA/KrishnaswamiB387/RA/PoolAdequacy/Thms.lean), [Adequacy](../../../Silmaril/SSA/KrishnaswamiB387/RA/Adequacy/Thms.lean) | `safeRet_poolTripleF` and `safeRet_poolTripleTotalF` transfer a sequentially consistent (SC) triple for a closed return-safe program with a finitely supported postcondition. The exit representative satisfies the postcondition on the erased **owned** part and keeps the other part exactly. Totality excludes both deadlock and divergence. |
| RA-D · ViewUp, ViewUpTot, [ViewUpStd](../../../Silmaril/SSA/KrishnaswamiB387/RA/ViewUpStd/Part1/Thms.lean) | `msgOrder` keeps locations, timestamps and values fixed as stored views grow. `Over.MsgOrder.rSafeD_up` and `.rSafeDTot_up` compare larger thread and message views with unchanged tokens. The larger view must be supported and current. Formula satisfaction implies currency and must be upward closed. Both posts must respect the order and growing known names. |
| RA-D, RA-X · ViewUpStd | `rSafeD_mono_view_std` and `rSafeDTot_mono_view_std` fix the memory. `lastVwPost_not_up` identifies the failed closure hypothesis in the [earlier write counterexample](../../../Silmaril/SSA/KrishnaswamiDec16/RA/ViewMono/Thms.lean). Arbitrary history-sensitive posts do not satisfy the rule. |
| RA-Q · [LawsTree](../../../Silmaril/SSA/KrishnaswamiB387/RA/LawsTree/Thms.lean) | `Code.ofTree` tracks finite returns and faults of model actions. `tree_read`, `tree_write_same`, `tree_write_write`, `tree_write_free`, `tree_alloc_write`, `tree_alloc_free` and `tree_commute` give framed safety and equal **erased** ends at current views. |
| RA-Q · [Laws](../../../Silmaril/SSA/KrishnaswamiB387/RA/Laws/Thms.lean), LawsTree | Commutation assumes separate owned parts, nonfaulting actions and knowledge of both arguments’ names. `commute_alloc_names` refutes unrestricted commutation with allocation. For a supported two-write tree and name-monotone posts, `rSafeD_write_write_of_write` allows insertion of the first write. `rSafeD_write_write_iff` allows deletion too with lifted assertions and posts and a current view. |

For typed programs use `run_triple_stdB387` and
`run_tripleTotal_stdB387`. As before, provide the initial assertion,
exclude the two inner effect-transfer rules and, for total mode, recover
the empty obligations at return. The new `Over.PoolTripleF.poolTriple`
and `Over.PoolTripleTotalF.poolTripleTotal` project back to the
earlier triples.

### New Silmaril consequences for frames and orders

- [Frames](../../../Silmaril/SSA/KrishnaswamiB387/Compatibility/Frames/Thms.lean)
  proves both converses. Under the same closed-safety and support
  hypotheses, `safeRet_poolTripleF_iff` and
  `safeRet_poolTripleTotalF_iff` characterize the exact-frame RA
  triples by the respective SC triples. No fairness assumption is used.
  `lockPool_totalF` and `lockPool_exits_frame` instantiate the
  results for the lock program in `lean/SSA/Std/ExampleLock.lean`.
- [Order](../../../Silmaril/SSA/KrishnaswamiB387/Compatibility/Order/Thms.lean)
  proves transitivity and antisymmetry of `Hist.Le` and `MLe`.
  This gives partial orders without changing instance search.

```lean
module
import Silmaril.SSA.KrishnaswamiB387.Compatibility.Frames.Thms
import Silmaril.SSA.KrishnaswamiB387.Compatibility.Order.Thms

open SSA

example {m n : RAV.Mem ℤ} (h : RAV.MLe m n) (h' : RAV.MLe n m) : m = n :=
  h.antisymm h'

example {V : RA.View ℤ} {m m' : RAV.Mem ℤ} {B : Finset ℤ} {x : Val ℤ}
    (h : RAV.RPoolExits (RAV.overT ℤ).MR (RAV.lockPool ℤ, RAV.Views.init V) m B x m') :
    ∃ p, SepAlg.Join p m m' :=
  RAV.lockPool_exits_frame h
```

### Boundaries of the comparison

The action-tree equations use a fixed frame. They do not establish
general equivalence along changing frames (RA-G) or equality of the
final timestamps. The two-write safety result does allow a frame
change. See the separate [moving-frame development](../../../Silmaril/SSA/RAMovingFrame/README.md)
and [RA comparison](../ssa-v2/comparisons/ra.md) for results
about the earlier store and scheduler. This extension does not prove
the proposed comparison with iGPS (RA-F), the whole-lock view
conjecture (RA-V) or a direct pool relation on un-erased RA histories
(RA-O). See the [scholarly references](ssa-krishnaswami-dec16.md#scholarly-context).

## Import and name tables

Import [`Silmaril.SSA.KrishnaswamiB387.Thms`](../../../Silmaril/SSA/KrishnaswamiB387/Thms.lean)
for all 583 topics. The source `lean/` tree is
`cb03061fba5df7825549afbbf3c5ae787220afcf`.

- For a smaller import, look up the source path in the
  [26 changed paths](../ssa-v2/delta-b387.tsv), falling back to
  the [418a92e manifest](../ssa-v2/delta-dec16.tsv). Seven
  topics are new. Sixteen earlier topics, the umbrella and two notes
  changed. The source umbrella now includes `RA.SafeTotLaws`.
- Combine the [nine additional name rules](../ssa-v2/b387-names.tsv)
  with the [earlier table](../ssa-v2/dec16-names.tsv).
  Apply the longest matching component prefix **once**.
  For example, `SSA.Ref.CDerOn.run_triple_ra` now refers to
  `SSA.Ref.CDerOnD16.run_triple_raB387`. For the earlier conclusion
  continue using `SSA.Ref.CDerOnD16.run_triple_ra`.
- Eleven lemmas moved from `RA/Laws` to `RA/{Act,Cur,Mem}`.
  The new headers re-export their previous proofs.
  `RA.View.set_set` and `RAV.join_exchange` also reuse earlier
  lemmas. In the view proofs the lock token is qualified as
  `SSA.cell` and the lifted interpretation is explicit.

## Verification

On the same [comparison criteria](ssa-krishnaswami-dec16.md#source-comparison-and-checks)
as at `418a92e`, all **16,625 public source-associated types**,
including **10,031 explicit theorems**, and **2,390 non-theorem
values** match. The new topics supply 182 added names and 21 changed
names. The other 16,422 use earlier declarations. All eight names
dropped from the source remain available. After translation, 813
types and 250 values required a destination-kernel definitional
equality check. Proof terms and compiler-generated helpers are
outside that comparison. The three syntax descriptors still have
hidden reduction.

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiB387.Thms
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiB387.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/B387.lean
```

The [public clients and audit](../../../tests/ssa/krishnaswami/B387.lean)
check all five versioned trees, including private proof bodies and
the eight retained topics absent from the new source. The only
permitted transitive axioms are `propext`, `Classical.choice` and
`Quot.sound`.
