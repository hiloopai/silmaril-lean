# Neel Krishnaswami’s SSA proofs at 9ba67f0

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md) wrote
*ssa-v2*, including the proofs in this extension. They are published
with his permission. The [original port](ssa-krishnaswami.md) stays at
`80df7eaef18731316a51ccf036a32b6eb662b033`. This guide describes
`9ba67f0f8893389fba9aa6efa79a30d9ad76d22f` (16 December 2026),
following [b387723](ssa-krishnaswami-b387.md). Its `lean/` tree is
`4c2167781be50f0c5c8239f17279ff4b7d98ae8d`.

Silmaril contributors adapted the public imports, names and proof layout.
Earlier versions and independent Silmaril results retain their own imports
and hypotheses. See the [references](../ssa-v2/papers.md) for
the work preceding this calculus.

Import [`Silmaril.SSA.Krishnaswami9BA.Thms`](../../../Silmaril/SSA/Krishnaswami9BA/Thms.lean)
for all 628 source topics. For a smaller import, look up the source path
in the [file index](../ssa-v2/delta-9ba.tsv) and use its `header`.

## Machines and thread trees

Paths in this table are relative to `lean/SSA/`. Names are relative to
`SSA`. For example, import
`Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Chain.Thms` for
`SSA.RAV.Atomic.no_lost_update`.

| Source | Public result | Scope |
| --- | --- | --- |
| [RA/Atomic/Chain](../../../Silmaril/SSA/Krishnaswami9BA/RA/Atomic/Chain/Thms.lean) | `RAV.Atomic.Chain.step`, `no_lost_update` | Steps preserve the chain invariant. If two consecutive CAS steps there succeed at the same address with the same expected value, the first wrote that value back. A failed CAS can read an older visible entry. |
| [RA/Atomic/Cell](../../../Silmaril/SSA/Krishnaswami9BA/RA/Atomic/Cell/Thms.lean), [Clauses](../../../Silmaril/SSA/Krishnaswami9BA/RA/Atomic/Clauses/Thms.lean) | `RAV.Atomic.machC`, `ASafe` | Cells record fractional ownership, a family and the first timestamp. Steps leave the cells unchanged. The safety relation supplies clauses for atomic allocation, CAS, exchange and unsharing. |
| [Tree/Erases](../../../Silmaril/SSA/Krishnaswami9BA/Tree/Erases/Thms.lean), [Thread/PoolErase](../../../Silmaril/SSA/Krishnaswami9BA/Thread/PoolErase/Thms.lean) | `Tree.Erases.dagger`, `PErases.out_eq` | Erasure respects iteration. Pool outcomes agree under equivariance, stuttering of the erased steps and absence of faults on the original pool. |
| [Thread/SafeDChoice](../../../Silmaril/SSA/Krishnaswami9BA/Thread/SafeDChoice/Thms.lean) | `Machine.Sched.safeD_choice_iff` | With growing posts and the part’s names known, safety of a choice is equivalent to safety of both branches. |
| [Thread/UnitNb](../../../Silmaril/SSA/Krishnaswami9BA/Thread/UnitNb/Thms.lean), [UnitDeadlock](../../../Silmaril/SSA/Krishnaswami9BA/Thread/UnitDeadlock/Thms.lean) | `Pool.NbU.of_piSafe`, `Pool.not_nbU_of_deadlock` | Given W1, equivariance, no invention, persistence, invariant formulas and both safety premises, some run completes or diverges at the reached environment state. The specified fork–join deadlock fails the unit test. |

```lean
module
import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Chain.Thms
import Silmaril.SSA.Krishnaswami9BA.Thread.PoolErase.Thms

#check SSA.RAV.Atomic.no_lost_update
#check SSA.PErases.out_eq
```

## Observing release/acquire runs

- In [RA/Along](../../../Silmaril/SSA/Krishnaswami9BA/RA/Along/Thms.lean),
  `RAV.Over.aExitsTo_iff`, `aCovers_iff`, `aDivAt_iff` and `aInfs_iff`
  compare runs beside changing frames to runs beside the erased
  environment. The initial view is current on the owned part, the
  sequentially consistent (SC) tree cannot fault there, and `RKnown`
  bounds the names of the environment, its state, tree, view and part.
  [RA/LawsAlong](../../../Silmaril/SSA/Krishnaswami9BA/RA/LawsAlong/Thms.lean)
  applies this to seven heap laws. These results compare erased outcomes.
- [RA/PoolAdequacy](../../../Silmaril/SSA/Krishnaswami9BA/RA/PoolAdequacy/Thms.lean)
  gives `RAV.safeD_poolTripleV` and `safeD_poolTripleTotalV`.
  The post keeps the initial frame exactly and a main-thread view
  above the initial view. It is current for the returned main-thread
  part. This need not include resources left by locks or other threads.
  The total result also needs a total SC scheduler triple.
- [RA/Erase](../../../Silmaril/SSA/Krishnaswami9BA/RA/Erase/Thms.lean)
  gives `RAV.RErases.outR_eq`. Here erasure removes stuttering ghost
  steps from *code*. The machine is equivariant, the original pool is
  fault-free and the outcomes retain histories. The stronger exit lemmas
  `exitsV_right` and `exitsV_left` also retain the final main-thread
  view up to renaming. `outR` itself forgets that view.

`RAV.RPoolExitsN9BA` records the final view. The moved definitions
`RPoolStuck9BA` and `RPoolDeadlocks9BA` take the machine before the
implicit result type and its nominal instance. Earlier clients can
still use the previous binder order.

## Marked terms, safety and signatures

The new `Ref.CTm9BA T Γ ξ l P` has a marking `ξ : Comp Γ`.
Computational values live in `ξ.ctx`. The argument of a ghost
observation is bound only in the logical context.
[Conc/Erase](../../../Silmaril/SSA/Krishnaswami9BA/Conc/Erase/Thms.lean)
defines total structural erasure to `ETm`. The tree comparison
`Ref.CTm9BA.den_er_reg` needs no typing. Erasure drops `observe`
and annotations on fork and lock creation. It retains ordinary
operations, including the designated `flip`.

[Conc/Sound](../../../Silmaril/SSA/Krishnaswami9BA/Conc/Sound/Thms.lean)
proves `Ref.CDerOn9BA.soundIn` for a moded safety relation. In
addition to the model, generator and selected equation laws, supply
read-only invariance when enabled. Equation validity is conditional on
transfer to SC. Selecting an inner effect-transfer rule requires this
transfer and preservation of effects. `Ref.scSafety` instantiates the
laws in both modes. The standard `Std.eff9BA` tracks read-only,
determinacy and nonblocking. The Silmaril lemma `Std.actSFx_fx`
projects the action effects from the earlier algebra with an executable
bit. The derivation construction checks the old `Ref.CRuleD16` tags
against the new constructors before reusing them.

[Sig/Transport](../../../Silmaril/SSA/Krishnaswami9BA/Sig/Transport/Thms.lean)
proves X5 for morphisms preserving erased axioms. `LEqv.toE` gives
the forward embedding into erased equality. `ESig.Hom.map_id` and
`map_comp` use heterogeneous equality at transported indices.
[Sig/Restrict](../../../Silmaril/SSA/Krishnaswami9BA/Sig/Restrict/Thms.lean)
gives a model reduct preserving the designated flip and location sort.
`Ref.ModelD16.val_map` proves X0 for values. The X2 results here
preserve equivariance and no invention of machine names. These results
leave reflection of erased equality and a threaded model reduct separate.

```lean
module
import Silmaril.SSA.Krishnaswami9BA.Sig.Functor.Thms
import Silmaril.SSA.Krishnaswami9BA.Std.ExampleLock.Thms

open SSA

example {E E' : ESig} (h : ESig.Hom E E') {Γ : Ctx E.sig}
    {L : E.sig.LTy} {P : E.sig.CTy} {e e' : E.Tm Γ L P}
    (p : E.Eqv e e') : E'.Eqv (h.map e) (h.map e') :=
  h.eqv p

example (g : Heap ℤ) :
    ¬ (Std.modelD16 ℤ).M.withSched.Blocked (Std.run29BA (𝔸 := ℤ)) g :=
  (Std.prog2_runs9BA g).2.2
```

## From derivations to runs

| Source | Public result | Scope |
| --- | --- | --- |
| [Conc/MetaFix](../../../Silmaril/SSA/Krishnaswami9BA/Conc/MetaFix/Thms.lean) | `Ref.CDer9BA.fix_pair_meet` | Two partial typings for one arrow block give a typing for the right side of the indicated fix-naturality instance. The conclusion is a typing. |
| [Conc/EraseEq](../../../Silmaril/SSA/Krishnaswami9BA/Conc/EraseEq/Thms.lean) | `Ref.CDerOn9BA.erase_reg`, `erase_ctxEq` | The partial projection `erase` must succeed in returning a label-calculus term. With the stated model, specification and axiom laws, re-embedding it preserves contextual equality. Use `er` for the total projection that keeps thread formers. |
| [RA/EraseTyped](../../../Silmaril/SSA/Krishnaswami9BA/RA/EraseTyped/Thms.lean) | `RAV.outR_er_std`, `run_triple_er_std`, `run_tripleTotal_er_std` | Closed standard programs, both inner equation-to-effect rules disabled. The initial owned heap satisfies the precondition, joins the frame and has a current view. Total typing requires the observation token in the exit assertion and rules out infinite runs and deadlock. |
| [RA/Adequacy](../../../Silmaril/SSA/Krishnaswami9BA/RA/Adequacy/Thms.lean) | `RAV.ctxEq_thr_std9BA` | Thread equations at standard specifications and axioms yield RA contextual equality with erased observations. Enabling determinacy or fix-uniformity requires the respective pool law. |
| [Std/LeTEq](../../../Silmaril/SSA/Krishnaswami9BA/Std/LeTEq/Thms.lean) | `Std.lockL_le_pool_not_teq` | Absorption by choice holds under pool equality and fails under equality at a type for the same lock programs and precondition. |
| [Std/UnitDeadlock](../../../Silmaril/SSA/Krishnaswami9BA/Std/UnitDeadlock/Thms.lean) | `Std.heldA_split9BA`, `dlProg_der`, `n3` | A held fraction splits into a held and an unheld fraction. The parent can retain the lock and wait for the child. The program has a partial typing without effect transfer, yet its unit is neither nonblocking nor read-only. |

## Finding names and checking the port

Since `b387723`, 46 Lean files were added, 115 changed and
`lean/SSA/Conc/Ex.lean` was removed. Its previous public header remains
available. The [index](../ssa-v2/delta-9ba.tsv) also records
25 changed or added note paths by hash. Three `header-only` rows denote
unchanged source files whose declarations now use new dependencies.

Overlay the file and name tables in order, keeping the last row for
each key. A deleted file has no current digest or header. For a source
name, replace the longest matching dot-separated prefix once. With no
match the name is unchanged.

| Revision | Paths and SHA-256 | Name prefixes |
| --- | --- | --- |
| `418a92e` | [All topics](../ssa-v2/delta-dec16.tsv) | [Base rules](../ssa-v2/dec16-names.tsv) |
| `b387723` | [Changes](../ssa-v2/delta-b387.tsv) | [Changes](../ssa-v2/b387-names.tsv) |
| `9ba67f0` | [Changes](../ssa-v2/delta-9ba.tsv) | [Changes](../ssa-v2/9ba-names.tsv) |

For example, `SSA.Ref.CTm` maps to `SSA.Ref.CTm9BA`, but
`SSA.Ref.CTm.CSemRel` still denotes `SSA.Ref.CTmD16.CSemRel`.
The suffixed lock and RA contextual theorems leave independent Silmaril
proofs available by their earlier names.

The source build with Lean 4.34.0 and the [library build](../../../lean-toolchain)
agree on 18,103 public source-associated types, including 10,953 explicit
theorems, and 2,628 definition values. Of these declarations, 14,608
reuse earlier modules and 3,495 belong to this extension. After name
translation, 854 types and 273 values needed definitional equality in
the destination kernel. The rest matched structurally. Each source header
exports the corresponding names, including 151 whose owning topic differs.
This comparison includes constructors, recursors and projections. It
excludes private names, generated helpers and proof-term identity.
Three syntax descriptors have hidden reduction.

```sh
lake build --wfail +Silmaril.SSA.Krishnaswami9BA.Thms
lake env leanchecker --fresh Silmaril.SSA.Krishnaswami9BA.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/Tip9BA.lean
lake env lean -DwarningAsError=true -DautoImplicit=false --run tests/ssa/krishnaswami/ClosureAudit.lean 637 \
  Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```

The [clients](../../../tests/ssa/krishnaswami/Tip9BA.lean) use ordinary
imports. The [audit](../../../tests/ssa/krishnaswami/ClosureAudit.lean)
checks private bodies too. It covers 628 current and nine earlier
topics and permits only `propext`, `Classical.choice` and `Quot.sound`.
