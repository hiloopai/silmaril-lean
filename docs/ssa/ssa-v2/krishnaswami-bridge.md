# Neel Krishnaswami’s SSA signatures, thread safety and CAS counter

**Neel Krishnaswami** wrote *ssa-v2* and the proofs at
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f` (16 December 2026).
Silmaril publishes them with his permission. The
[notice](../../../NOTICES/KrishnaswamiSSA/README.md) records the original
pin `80df7eaef18731316a51ccf036a32b6eb662b033` and third-party credits.
Silmaril supplied the record conversions, module layout, aliases and clients.

Import [`Silmaril.SSA.KrishnaswamiBridge.Thms`](../../../Silmaril/SSA/KrishnaswamiBridge/Thms.lean)
for this cut and the [earlier releases](krishnaswami-message.md).
The narrower imports end in `Generic.Thms`, `Models.Thms`, `SC.Thms` or `RA.Thms`.
For safety on pool runs at `6e048a65`, see the [validity proofs](krishnaswami-validity.md).

- [Use the counter with an owned cell](#use-the-counter-with-an-owned-cell)
- [Move between signature and model APIs](#move-between-signature-and-model-apis)
- [Transport safety and observe faults or blocking](#transport-safety-and-observe-faults-or-blocking)
- [Compare the twelve commits](#compare-the-twelve-commits)
- [Recheck the release](#recheck-the-release)

## Use the counter with an owned cell

The program allocates an ordinary cell containing zero, allocates an atomic
counter at zero, then uses the CAS loop to increment it once.
[The closed proofs](../../../Silmaril/SSA/KrishnaswamiBridge/RA/Atomic/InstCounter/Thms.lean)
exclude faults from any memory and view. **Any exit returns a number.**
They give no exact result, termination or fairness guarantee.

```lean
module

import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.InstCounter.Thms

open SSA RAV RAV.Atomic

example {m m' : Mem ℕ} {V V' : RA.View ℕ} {N : Finset ℕ} {x : Val ℕ}
    (h : RPoolExitsV (Atomic.mach ℕ)
      (St.init (Tree.forget (countUse (Counting.IFml ℕ))), Views.init V) m N x V' m') :
    ∃ n : ℕ, x = Val.num n :=
  Counting.countUse_exits_nat h
```

In [`CounterFam.counterOnce_triple`](../../../Silmaril/SSA/KrishnaswamiBridge/RA/Atomic/Counter/Thms.lean),
the precondition is `Q(0) ∗ J`. The family must accept one more unit
(`J ∗ Q(n) ⊆ Q(n+1)`), admit only numbers and have view-monotone `J`.
The formula interpretation must be view-monotone and each family case precise.

`SSA.RAV.Atomic.Counting.countFam c` takes `J = c ↦ 0`.
The family is empty ownership at zero, `J` at one and false elsewhere.
`count_precise` proves precision. In `countUse_triple_inst` the allocation
provides the unit. The [counter client](../../../tests/ssa/krishnaswami/BridgeCounter.lean)
exhibits a history with domain `{c}` and proves `J ∗ J` empty. The
two-increment example `counterUse` still uses `J = emp`.

Adding the `count` constructor changes the concrete family, token formulas
and every program instantiated with them. `Counting` therefore includes
fresh counter, lock and [message instances](../../../Silmaril/SSA/KrishnaswamiBridge/RA/Atomic/InstMsg/Thms.lean).
The generic programs and triples are shared. Existing `CASUse.IFam`,
`CASUse.IFml` and `Atomic.msgSem` keep their types.

## Move between signature and model APIs

Names below are relative to `SSA`. These are B1/B2 of
`notes/concurrent/signature-proposal.md` §1.7.

| Public header | What can be specified independently |
| --- | --- |
| [Sig.Des](../../../Silmaril/SSA/KrishnaswamiBridge/Sig/Des/Thms.lean) and [Sig.EEqv](../../../Silmaril/SSA/KrishnaswamiBridge/Sig/EEqv/Thms.lean) | `Sig.Des` groups the existing typed `Sig.Flip` and the location, thread and lock types. `Structured.ESig` accepts arbitrary region axioms. `ofDes` selects the four flip laws. |
| [Ref.Model](../../../Silmaril/SSA/KrishnaswamiBridge/Ref/Model/Thms.lean) | `Ref.Interpretation` gives nominal base sets, equivariant pure operations and location names. Its separation algebra is a parameter. `Ref.Structured.Model` adds a machine, flip and its step law. |
| [Conc.Model](../../../Silmaril/SSA/KrishnaswamiBridge/Conc/Model/Thms.lean) and [Conc.TermNode](../../../Silmaril/SSA/KrishnaswamiBridge/Conc/TermNode/Thms.lean) | `Ref.ThrNames` requires two equivariant name representations with `nm (of a) = a`. `Ref.Interpretation.NameTy.supp_of` bounds support without a machine. `Ref.Structured.ThrModel` adds formulas, equivariant meanings and levels. Its `des` collects the four designations. |

Use `.flat` with the existing `ESig`, `Ref.ModelD16` and
`Ref.ThrModelD16` judgments. Use `.structured` in the other direction.
The records have different constructors. **Both round trips reduce to the
identity**, including the dependent thread-model index. The flat APIs
also accept `ESig.ofDes`, `ModelD16.ofInterpretation` and
`ThrModelD16.ofNames`. See the [checked conversions and thread clients](../../../tests/ssa/krishnaswami/Bridge.lean).

## Transport safety and observe faults or blocking

| Claim | Proof and boundary |
| --- | --- |
| Relabel a thread tree | [`Tree.relabel`](../../../Silmaril/SSA/KrishnaswamiBridge/Thread/Relabel/Thms.lean) preserves bind, iteration and thread nodes. `forget_relabel` commutes with forgetting formulas. Return maps must be bijective. Injectivity on kinds and arguments gives injectivity of relabelling and reflection of support. |
| Move RA safety to a larger machine | [`RAV.RSafeD.relabel`](../../../Silmaril/SSA/KrishnaswamiBridge/RA/Atomic/Relabel/Thms.lean) transfers safety from the restriction using return bijections. `rSafeD_relabel_iff` also needs injectivity. |
| Run an ordinary tree at the atomic stage | [`RAV.Atomic.aSafe_inStage_iff`](../../../Silmaril/SSA/KrishnaswamiBridge/RA/Atomic/RelabelCell/Thms.lean) lifts ownership, formulas and posts with empty atomic cells. Forward transport needs both posts monotone in known names. The reverse does not. |
| Obtain pool results | [`inStage_not_faults`, `inStage_exits`](../../../Silmaril/SSA/KrishnaswamiBridge/RA/Atomic/RelabelSound/Thms.lean) need inhabited formulas and an initially known whole, split with the environment, with no handles or locks. The exit post holds at a representative of the nominal result. The `RValidReg` versions also require the precondition, current view, support bounds and an explicit equation exhibiting a tree over ordinary actions. This cut does not derive that equation for arbitrary ghost terms. |
| O0 local faults | [`SC.Pool.ThrFault` and `LFault`](../../../Silmaril/SSA/KrishnaswamiBridge/Thread/PoolFault/Thms.lean) test each thread’s part, frames and stop token. `Fault.lfault` embeds whole-pool faults. `Good.run_not_lfault` excludes local faults throughout a good run. Reducing the action test to a step on the part alone requires `PersAct` and known argument names. |
| G4 blocking | [`SC.Pool.LeS.replace_stuck`](../../../Silmaril/SSA/KrishnaswamiBridge/Thread/PoolStuck/Thms.lean) requires **both** the existing order and `ShowsStuckS`, a known good pool, a compatible stop token, W1, persistent actions, equivariance and `NoInvent`. Stuck means a reachable nonempty pool with no bottom thread, step or environment move. The final environment state is observed. |
| Limits of adding blocking to the order | [`SC.Std.n1_not_showsStuckS` and `not_showsStuckS_acquire_acquire_std`](../../../Silmaril/SSA/KrishnaswamiBridge/Std/Stuck/Thms.lean) refute the extra observation for cancelling acquire/release and swapping acquisitions of two distinct locks. The [generic witnesses](../../../Silmaril/SSA/KrishnaswamiBridge/Thread/PoolStuckLaw/Thms.lean) use half shares and precise formulas. For the swap, the first formula admits the empty part. |

For the same lock tests with an observing environment, see [open-pool blocking](comparisons/open-lock.md).

O0 and G4 leave the original `Fault`, pool order and validity judgments
unchanged. The larger proposals in `notes/concurrent/invariant-safety.md`
and `notes/concurrent/refinement.md` are separate from these results.

## Compare the twelve commits

Paths in the Lean column are relative to `lean/SSA/`.
The [delta](delta-bridge.tsv) gives exact paths, SHA-256 and headers.
Apply it over the [preceding inventory](delta-message.tsv). It includes
all 35 changed files and three unchanged files with new public headers.

| Commit | Lean delta or note |
| --- | --- |
| `242dd9a3` | `RA/Atomic/Relabel{,Cell,Sound}` and RA layer import. |
| `cd2aa137` | CAS notes only. |
| `6e4c3fde` | `Generic/Machine/Run/Sys` adds dead states and simulation lemmas. |
| `79fb8e72` | `SC/Thread/PoolStuck` and SC layer import. |
| `725f07ac` | `SC/Thread/PoolStuckLaw`, `SC/Std/Stuck` and SC imports. |
| `7c5bc62c` | Extract `Generic/Thread/Relabel` from RA. The generic layer exports it. |
| `6b0f7efd` | Fork notes only. |
| `e206962c` | `RA/Atomic/{Counter,Inst,InstCounter}`. `InstMsg` has unchanged text but uses the new family. |
| `6528c25a` | B1/B2, including the move of `Sig.Flip`. `SC/Conc/EraseLab` changes local notation. [Transport](../../../Silmaril/SSA/KrishnaswamiBridge/Model/Transport/Thms.lean) now specializes the general map proofs via `Equiv.toMap`. Effectful and label transport still require preservation of iteration. `TransportMap` changes documentation only. |
| `9b0aa739` | CAS notes only. |
| `191ec305` | Refinement notes only. |
| `e62cbca4` | `SC/Thread/PoolFault`, SC imports and layout. |

Git trees are `6cfcc5f1568ca74968d48025a48e051115ff4b04` for `lean/`
and `6210aceb35ecb174903efe93e8195f5bc4e43b6a` for `notes/`.

To find a kernel constant, first try an **exact** entry in
[bridge-records.tsv](bridge-records.tsv). Otherwise use the longest matching
component prefix in [bridge-names.tsv](bridge-names.tsv). If neither applies,
use the [earlier name tables](krishnaswami-message.md#revision-tables-and-checks).
The SC layer adds 69 aliases for the historical pool and standard-model namespaces.

Of the 320 source entries implemented in this release, 214 have new
source names and 106 change public targets. Twelve old source names
moved with the fields for base types, pure operations and names to
`Ref.Interpretation` and `Ref.ThrNames`. Clients of the flat records
can continue to use the original projections and instance.

## Recheck the release

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiBridge.Thms
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiBridge.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/Bridge.lean
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/BridgeCounter.lean
lake env lean -DwarningAsError=true -DautoImplicit=false --run tests/ssa/krishnaswami/ClosureAudit.lean 707 \
  KrishnaswamiBridge KrishnaswamiMessage KrishnaswamiCASUse KrishnaswamiProtocols KrishnaswamiCAS \
  KrishnaswamiAtomic KrishnaswamiMarked Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 \
  KrishnaswamiDec16 KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
node tests/ssa/krishnaswami/check_docs.cjs
```

All 702 imports were located, including 697 leaves. Each layer exposes
every required leaf, along with some historical dependencies. For example,
reusing `Sig.Flip` imports its earlier model header.

| Layer import | Required leaves | Additional current leaves visible |
| --- | ---: | ---: |
| [Generic](../../../Silmaril/SSA/KrishnaswamiBridge/Generic/Thms.lean) | 357 | 61 |
| [Models](../../../Silmaril/SSA/KrishnaswamiBridge/Models/Thms.lean) | 25 | 47 |
| [SC](../../../Silmaril/SSA/KrishnaswamiBridge/SC/Thms.lean) | 462 | 15 |
| [RA](../../../Silmaril/SSA/KrishnaswamiBridge/RA/Thms.lean) | 460 | 4 |

Following actual constant references through types and private proofs
found just one current declaration used outside the permitted source
layers, the shared [codiagonal](krishnaswami-message.md#choose-a-layer-import)
`TypeModel.Rel.codiag`. The isolated SC and RA imports resolved all
3,158 and 2,810 SC spellings required by their respective closures.

The [axiom audit](../../../tests/ssa/krishnaswami/ClosureAudit.lean) also
covers ten historical topics and private proofs. Only `propext`,
`Classical.choice` and `Quot.sound` occur.

Comparison with Lean 4.34.0 covered 19,160 public source-associated types,
including 11,632 explicit theorems and the two inherited parent projections,
and 2,861 definition values. All 34 structured entries matched structurally.
Consumers use the flat representations in the record table. In particular
the constructor applications in `Model.restate`, `Model.restrict`,
`SC.Std.model` and `SC.Std.thr` use the adapters above. After translation,
2,108 types and 451 values required kernel definitional equality. The
rest matched structurally. This comparison excludes proof-term identity,
private names and other generated helpers.
