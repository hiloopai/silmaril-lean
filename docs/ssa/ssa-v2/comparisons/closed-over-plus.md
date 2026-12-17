# Does a closed release–acquire program preserve possible deadlock?

**Yes, in Neel Krishnaswami’s non-atomic model, from a locally valid
SC start with a current owned view.** The comparison works in both
directions even for programs with holes. It distinguishes an infinite
run from a run that blocks.
For programs and fillings typed on runs, see [RA contextual order and native safety](ra-standard-order.md).
For partial safety by erasure and its framed exit guarantee, see [RA-R1](ra-erased-runs.md).

In *ssa-v2*, `notes/concurrent/refinement.md` §§4.7 and 4.14
(lines 887–895, 1693–1695 and 1869–1899), Krishnaswami asks for
deadlock-sensitive observations on the RA machine and in typed contexts.
The [switch][switch] at `34bc3cf80b02eafb96fb7b0a80c29d796183b95d`
makes mutual run order the standard equality and drops the axiom exchanging
two acquisitions. The comparison uses the [published calculus][cut] at
`aec6fb553e800aebde68380dab7b86ef6da49fba`.
See the [notice][credit] for the original pin and third-party credits.

At `40205948d21147ae5b2b42aff969102051e0c930` the note still lists
RA out⁺ as open (lines 1913–1914). In `lean/SSA/RA/Adequacy.lean`,
the author now calls the equality on runs `eqPool` and the four-clause
equality `eqPoolS`. This guide uses the published names `eqPoolR`
and `eqPool`, respectively. The scheduler, SC `LeR` and `outPlus`,
and atomic world steps are unchanged.

Krishnaswami supplied the machines, [SC observation][sc], run order,
derivations and programs. The RA observation and proofs below are new
Silmaril results. The earlier law tables and outcome functions are unchanged.

## What a run shows

[`outRPlus`][defs] uses the same convention as `Machine.outPlus`.
A possible fault gives outer `none`. Otherwise the result is `some O`.

| Member of O | Witness |
| --- | --- |
| `none` | A reachable stuck pool, including a defined action with no outcomes |
| `some none` | Possible divergence, including a thread at bottom |
| `some (some r)` | A possible return with result and memory bound together in `r` |

Several tags may occur. `erased` maps only the history memory in a return.
`closed` starts a single main with `Views.init V` and forgets thread annotations.
It keeps ghost actions.

## Proof index

Import `Silmaril.SSA.Refinement.ClosedOverPlus.Thms`. Names below are in
`SSA.Refinement.ClosedOverPlus`. Let `R : RAV.Over M Mem`.

| Test | Guarantee and premises |
| --- | --- |
| [Any pool][closed] | `erase_iff` gives equality with SC exactly when a possible RA fault implies a possible SC fault. Both observations may be masked. `erase_of_not_faults` combines [legacy erasure][out] and [blocking in both directions][blocked]. |
| [Initialized main][closed] | `of_validRuns` uses `Pool.ValidRuns` at `(h, emp)`, empty stop post and `R.CurAt V h m`. [Local validity excludes every reachable RA fault][safety]. The idle frame may be stale. |
| [Two trees][closed] | `le` and `equiv` take the actual `Pool.LeRet` or `EquivRet`, which already supply both validities. They use I0, meaning no SC action returns `some ∅`. No nodewise safety or support bound on the frame is needed. |
| [Programs with holes][context] | `ctxLe_iff` and `ctxEq_iff` preserve and reflect `Fill.CtxLeR` and `Fill.CtxEqR` on the [original test domain][tests]. Neither direction needs I0. For pointwise run order at the holes, `holed_le` and `holed_equiv` use I0 and equivariant formula semantics. They also work without bounding the frame’s names. |
| [Reduced calculus][typed] | `equation` proves contextual equality in the preceding sense. `plug` gives equality and excludes faults in **every syntactic region context** typed by `SSA.RunOrder.Ref.CCtxDer`, at every environment satisfying its precondition with empty tokens and a current owned view. |

For the contextual equivalences, both fillings have the hole types and
the program is safe with an empty main stop post. [Preservation][reflection]
uses the actual RA input. Reflection lifts the whole SC input to a current
history, including the frame. The result concerns erased outcomes in
these tests. It makes no assertion about equality of raw histories or
arbitrary open RA observers.

## Which rules may be enabled?

For a switched `SSA.RunOrder.Ref.CDerOn` equation, assume valid
specifications and effects, axioms sound at the type on valid inputs,
and I0 on the base SC machine. The [proof][derivation] uses
`sat_eqPoolR_ra` for the reduced table and [`poolR_detSound`][det]
for the same run equality. It derives congruence of a typed context
directly, without representing that context by a single tree with holes.

- At the inner flag all rules are allowed.
- At the outer flag, unrestricted `fixUnif`, if enabled, requires
  `(eqPoolR R).Unif`. No such hypothesis is needed for `fixUnifN` or
  `det`. The context’s own rule set is unrestricted.
- `standard` discharges the model premises when the outer equation
  rules exclude `fixUnif`. The old table has a [two-lock obstruction][cut].
  No uniformity result for a different order is used here.

[`standard_plug_sc`][typed] is a worked reflection for the standard
heap. Under the same rule restriction as `standard`, give the typed
context, environment, token-free input satisfying its precondition and
`Join h g w`. Lift `w` to its history and current view, apply `plug`,
then erase both fault-free results. This yields SC `outPlus` equality
and excludes faults at `w`.

Atomic CAS is outside `Over`. The [exclusive-guard result][guard] for
`ra/cas.md` §7.1 uses initialized, compatible ownership transfers and
a lock protocol with a monotone interpretation and exclusive guard.
The guard excludes all old free entries. With any positive token share,
an issued unlock CAS must succeed. This proof takes no equation-law
premise, so the switch leaves the history test and its obligations intact.

## Check three programs

[The clients][examples] use Krishnaswami’s typed programs.
`n3` has the unique **raw** observation of deadlock. The parent holds
the lock needed by the child it joins. [The four stages][n3] exclude
return and divergence, and pool progress supplies a deadlocked run.
`prog3_out` has the unique **erased** return 7 with the input heap
unchanged after allocation, read and free. Both inputs own the empty
heap, so every memory and view works. `stale` changes only the view
of a valid singleton read and changes a nonfaulting result to a fault.

Save this block as `Client.lean`.

```lean
module

import Silmaril.SSA.Refinement.ClosedOverPlus.Thms

open SSA SSA.RAV SSA.Designated.Ref SSA.Designated.SC.Std
open SSA.Refinement.ClosedOverPlus

-- Include all reduced laws, det, and the name-preserving loop rule.
example : CtxEq (overT ℕ) (thr ℕ).sem
    (regTy lty7 (obsA (thr ℕ) [] ⊤ ∅)) ∅ (regFill prog3) (regFill exit7) := by
  let rules := fun (b : Bool) (c : SSA.Ref.CRuleD16) => b = true → c ≠ .fixUnif
  have d := SSA.RunOrder.Ref.CDerOn.mono (R' := rules)
    (fun _ _ h _ => h.2.2) (SSA.RunOrder.SC.Std.prog3_eq (𝔸 := ℕ) true)
  exact standard (fun _ h => h rfl rfl) d

-- Reflect a typed stoup context to SC, owning the empty part of any heap.
open scoped ProdAlg in
example (w : Heap ℕ) :
    let left := run (St.init (Tree.forget ((CTm.slet .stoup (prog3 (𝔸 := ℕ))).den ())))
    let right := run (St.init (Tree.forget ((CTm.slet .stoup (exit7 (𝔸 := ℕ) (Γ := []))).den ())))
    (model ℕ).Mt.withSched.outPlus left w = (model ℕ).Mt.withSched.outPlus right w ∧
      (model ℕ).Mt.withSched.outPlus left w ≠ none :=
  standard_plug_sc (fun _ h => h.2.2 rfl) (SSA.RunOrder.SC.Std.prog3_eq true)
    (K := fun _ _ => True) (C₁ := .sletR .stoup .hole)
    (.sletRegR (.stoup trivial .part) .hole)
    () (o := Obs.obs ⊤ ∅) ⟨rfl, rfl⟩ (SepAlg.join_comm (SepAlg.join_emp w))

-- Recover actual scheduler reachability from the singleton.
example (V : RA.View ℕ) (m : RAV.Mem ℕ) :
    RPoolDeadlocks9BA (overT ℕ).MR
      (St.init (Tree.forget ((dlProg (𝔸 := ℕ)).den ())), Views.init V) m :=
  (deadlock_mem_iff (SSA.Refinement.ClosedOverPlus.n3 V m)).mp (Set.mem_singleton _)

#check prog3_out (RA.View.zero (𝔸 := ℕ))
#check stale (7 : ℕ)
#print axioms ctxEq_iff
#print axioms plug
```

```sh
topic=Silmaril.SSA.Refinement.ClosedOverPlus.Thms
make check CHECK_TARGETS="+$topic"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$topic"
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[switch]: ../../../../Silmaril/SSA/KrishnaswamiRunOrder/RA/Adequacy/Thms.lean
[cut]: ../krishnaswami-run-order.md
[sc]: ../../../../Silmaril/SSA/KrishnaswamiPoolContexts/Thread/PoolAdequacyR/Defs.lean
[defs]: ../../../../Silmaril/SSA/Refinement/ClosedOverPlus/Defs.lean
[closed]: ../../../../Silmaril/SSA/Refinement/ClosedOverPlus/Closed.lean
[out]: ../../../../Silmaril/SSA/KrishnaswamiDec16/RA/Out/Thms.lean
[blocked]: ../../../../Silmaril/SSA/KrishnaswamiDec16/Compatibility/Total/Thms.lean
[safety]: closed-over.md
[context]: ../../../../Silmaril/SSA/Refinement/ClosedOverPlus/Context/Thms.lean
[tests]: ../../../../Silmaril/SSA/Refinement/ClosedOverPlus/Context/Defs.lean
[typed]: ../../../../Silmaril/SSA/Refinement/ClosedOverPlus/Switch.lean
[reflection]: ../../../../Silmaril/Proofs/SSA/Refinement/ClosedOverPlus/Context.lean
[derivation]: ../../../../Silmaril/Proofs/SSA/Refinement/ClosedOverPlus/Switch.lean
[det]: ../../../../Silmaril/SSA/Refinement/Outer/Runs/Thms.lean
[guard]: guard-transfer.md
[examples]: ../../../../Silmaril/SSA/Refinement/ClosedOverPlus/Examples.lean
[n3]: ../../../../Silmaril/Proofs/SSA/Refinement/ClosedOverPlus/Deadlock.lean
