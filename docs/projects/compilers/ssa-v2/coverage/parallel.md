# From two threads to fork and join

**[Neel Krishnaswami][notice]**, *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
**Par**, **Threads** and **Fork** below denote his
`notes/lab-assertions-par.md`, `notes/lab-assertions-threads.md` and
`notes/lab-assertions-fork.md`. Fork is a plan with successive decisions.
The [pinned proofs][port] are Krishnaswami's. The linked comparisons
distinguish later revisions and [third-party sources](../papers.md).
[ParallelAudit][api] adds the results below without changing the pin. Names are in `SSA`.
Scheduler and safety predicates are in `SSA.Machine`.

## Results that change how to read the notes

Passage | Decision and public proof
---|---
Par §8.7, unrestricted acquisition | **Sequencing fails for agreement.** [`ParallelAudit.Untracked.temporary_agree`][untracked] erases allocation and free in every heap frame. Append a take returning the address of a zero cell. On the empty heap `bound_exit`, `bind_not_faults` and `bind_out_ne` show a private reply that immediate take cannot return. `not_noInvent` refutes I8. This concerns equality. Supported partial triples still compose under equivariance alone.
Par §8.8, fresh name and take | [`keepSet_newSet`][transfer] identifies the fresh-step outcomes on the extended state. `Machine.new_take_known` exchanges the two operations with their replies in fixed slots, in every frame of any part carrying knowledge. It uses equivariance, I8 and support distribution over joins (W1). Take may have no outcome. The family is independent of the new name.
Par §10.1, choice | **Correction.** [`ExecGhost.choiceSched`][extend] supplies the scheduler for any machine at universe zero. The existing `choice_equivariant` and new `choice_progress`, `choice_noInvent`, `choice_localAct` preserve equivariance, I0, I8 and I9 respectively. `Machine.Sched.localAct` and [`choice_nb`][choice] hold. Keeping the reply refutes both determinism and semantic read-only on any inhabited precondition (`choice_not_det`, `choice_not_ro`). Unchanged memory alone is insufficient.
Par §§10.4, 10.6, 10.10 | [`Sched.exitsTo_inter_assoc`, `faults_inter_assoc`][assoc] compare both bracketings under equivariance and a common support bound. `divD_inter_assoc` uses I8, `diverges_inter_assoc` uses both machine laws. Project the inner scheduler's choices and rebuild an infinite path. A choice *inside* a thread remains a step. `inter_assoc_ne` and `seqS_assoc_ne` refute literal equality, even with three bottom children. General simulation can lose divergence. The observational equivalences impose no fairness and give no bijection of schedules.
Fork §1.2, Threads §2.1 | [`Std.heldA_split`][shares] adapts Krishnaswami's `cellA_split`. For positive rational shares summing to at most one, a held cell equals one held and one plain share of the same formula. Halving preserves exactly one holder.
Threads §§9.1–4, Fork §3.4 | **Progress without termination.** [`GoodPool.run_not_blocked`, `SafeT.run_not_blocked`][api] exclude every finite blocking path in any compatible frame with the total clauses on. Require equivariance and W1. The closed rule starts with empty tokens and obligations, a known heap and a nonempty formula type. No ordinal decrease or I8 is needed. [`repeat_safeT`, `repeat_diverges`, `repeat_not_safeTot`][choice] separate the greatest and least relations on a real scheduler loop.

### Threads §10.5 and Fork decisions 10, 17, 21–22

The [closed test](../comparisons/contexts.md#which-context-comparison)
observes the scheduler after erasing formulas. A blocked path contributes
nothing. Open pool tests also see coverage, divergence at a position and
infinite marked interaction. Adequacy goes from open to closed. The
converse fails.

* [`Pool.Fill.equiv_unionPre`][tests] splits open comparison at each
  part. With a common post, every branch's closed tests are also
  admitted at the union. The converse rule for **closed equalities**
  holds exactly if all answers at the union are functions of the family
  of branch answers on valid fillings (`ctxEq_unionPre_iff`). This
  expresses the double orthogonality test for a nonempty family.
* [`ctxEq_observed_union`][select] changes each of two equivariant
  fillings one branch at a time. [`ctxEq_observed_exists`][witness]
  uses **one** equality at a contract with a witness argument. The
  fillings and post ignore the witness. Both proofs require an
  equivariant test, safe with the same part and open-equivalent to
  returning a valid selector, and the machine hypotheses of P6.
  Witness names must be known. The unconditional closed rules remain open.
* [`ctxEq_functional_union`, `ctxEq_functional_exists`][observe]
  implement those tests with the pinned ghost **observe**. Each admitted
  heap contains a witness for an equivariant family of predicates.
  `Fam.functional_iff_disjoint_frames` says that distinct replies
  must remain disjoint after adding arbitrary frames. Different values
  of one owned cell pass this test. Two exact cells at different
  addresses can coexist and fail it. `Pool.observe_selects` proves
  the name bound, safety and open equivalence to a pure return.
  Binary dispatch allows any permutation-invariant decoder.
  The closed results use local base actions, W1, equivariance and I8.

**What a nonterminating thread hides (§§10.5, 10.8).**
[`out_then_bot_iff`][div] gives the exact sequential condition
for a supported prefix under equivariance. It must be fault-free
and able to exit or diverge. Some paths may block. In a fault-free
pool under I8, `out_run_then_bot` gives just divergence as soon as
such a thread is active. Detachment cannot remove an unfinished
child. [`out_run_exhale_bot` and `out_run_bot`][div] apply because
a nonfaulting exhale has a reply.

**Even before the thread is active.** [`Pool.Fill.ctxEq_exhale_bot`][release]
proves the §10.5 example for *every* pinned safe, non-stopping
`Holed` program under the hypotheses of region adequacy. Each hole
exhales and then diverges. Its predicate may depend on the argument.
The holes share a witness type and the exhaling filling must have the
contract. Replacing each call by bottom keeps the whole outcome set.
A program that bypasses the holes can still return.

* [Mark each call][mark] by adjoining two indistinguishable witnesses
  to its exhale. This operation always faults, so it cannot head a
  safe subtree. It serves only to construct a common tree.
* [Interpret each marker][restore] as either filling. The interpretation
  commutes with bind and least iteration. [Induction over the certificate][holed]
  compares each reading with actual substitution, even if an uncertified
  branch inspects the filling. [Match closed runs][match] up to an active
  marker. Then each side can diverge and neither can exit.
* For the [typed fix-sim witness](../comparisons/contexts.md#scope-of-414),
  [`simulation_ctxEq` and `simulation_not_equiv`][release] use the
  **same** fillings and contract. Only the releasing side lets an open
  observer acquire the cell. Finite coverage suffices to distinguish them.
  This settles the example. General closed fix-sim stays open.

## Where the other claims are checked

Passage | Evidence and boundary
---|---
Par §§1–2, 6–7, 10.2–3, 10.5–12 | [Two-thread comparison](../comparisons/parallel.md), [image and interference examples](../assertions.md#parallel). The old process list and product effect were superseded. Serialize the **local, unblocked** thread first. Inhale can distinguish the other order. Fixed frames miss temporary releases. Named paths repair unrestricted sequencing and feedback. [`Safe.and₀`, `safe_lift_iff`, `Safe.roInv_joined`][joined] distinguish retaining the whole from retaining the parent's part. The image theorem for escaping children compares **closed** outcomes.
Par §§8.1–8, 11.1 | [Finite lock context][retained]. Hidden names refute treating reacquisition as fresh inhale. `take_inter_triple` drops the heap-name bound with closed, determinate, distinct designated transfers. With knowledge, quantify over every initial known set. [Whole-thread triples][plain] project from plain to tracked under the action discipline. Reflection needs extra premises. Forgetting one step can change its binders.
Par §§9, 11.3–5, Fork §§5, 7 stages 7–8 | [RA](../comparisons/ra.md), [refinement](../comparisons/ra-order.md), [registry and dynamic locks](../release.md#lock-claims-in-the-two-schedulers). Exact stores refute all six heap equations. A specification fault is top. Later views replay against earlier views under the history conditions. Exact heap transfer excludes free. [Dvir, Kammar and Lahav](../comparisons/ra-dkl.md) use a different machine and closure. The view copy/merge protocol gives no blanket C11 comparison.
Threads §§1–5, 7–9, Fork §§1–3, 8 | [K1–K8](../concurrent.md#safety), [safety clauses](../comparisons/traces.md#safety). Scheduler and pool match restricted exits, fault, block and divergence. Raw allocated ids can differ. Invalid operations may fault. The table records held status without an owner. Tokens enforce transfers. An exit can leave resources in locks or unjoined children. [`Safe.safeTot_iff`][lift] requires progress through changing frames to lift a base safety proof to the least relation.
Threads §§6, 10.1–8, Fork §§6–9 | [Typed rules](../comparisons/rules.md), [thread laws and counterexamples](../concurrent.md#thread-laws). A stopping main body cannot be substituted for a returning child. Nested forks require scoped returns or the weaker path condition `ChildStops`. A relay id is observable. Fork motion requires total local prefixes in the open laws. Whole-lock cancellation is two-way, shared cancellation one-way. Run tokens exclude the earlier absence test. [Precise release and named environments](../comparisons/traces.md) qualify the two simulation methods. [Feedback](../concurrent.md#failed-and-deferred-equations) separates a round equation from its loop conclusion.
Fork §§4, 7, 9 | [Fairness](../concurrent.md#fairness) distinguishes weak and strong scheduling, message propagation and a reachable bottom within a turn. A finite prefix can also finish, block or fault. The handler is relational. The [resumption quotient](../concurrent.md#segments) has a bounded finality theorem and an obstruction for the unrestricted powerset.

The fresh-address probe sketch in Threads §10.4 is **not** a standard
heap execution. That signature lacks the probe, and fresh runs avoid
earlier binders. Use the typed temporary-release counterexample linked
above for the failure of fixed-frame read-only reasoning. Fork §1's
cell protocol for returning arbitrary child values and its general
nondefinability remark are proposals without a specified encoding test.
Par §§8.5, 8.8, 11 leave equality after forgetting unused known names
and a full calculus for live residual children open. Threads §9.4 gives
no level inference procedure. The [I3/I9 separation](../comparisons/actions.md) addresses Par §11.7.
The [release checklist](../release.md#release-checklist)
tracks separate typing, equation and effect audits.

## Reproduce

Run `lake build --wfail +Silmaril.SSA.ParallelAudit.Thms`. Save the
following as `Client.lean` and run
`lake env lean -DwarningAsError=true Client.lean`.

```lean
import Silmaril.SSA.ParallelAudit.Thms

open SSA SSA.ParallelAudit.Untracked

example : (machine ℕ).Agree (temporary ℕ) (Tree.ret Tick.tick) Set.univ :=
  temporary_agree

example : (machine ℕ).out ((temporary ℕ).bind fun _ => Tree.op (claim ℕ)) Heap.empty ≠
    (machine ℕ).out (Tree.op (claim ℕ)) Heap.empty := bind_out_ne

example (w : Heap ℕ) :
    (heapMachine ℕ).withSched.Diverges
      (run (St.init (Tree.thr (heapSched (𝔸 := ℕ)).repeatChoice))) w :=
  (heapSched (𝔸 := ℕ)).repeat_diverges heap_equivariant w

#print axioms Machine.SafeT.run_not_blocked
#check Machine.Sched.diverges_inter_assoc
#check Pool.Fill.ctxEq_observed_union
#check Pool.Fill.ctxEq_observed_exists

example (l : ℕ) (v v' : Val ℕ) (ne : v ≠ v') :
    Disjoint (SepAlg.star ((Std.ptValF l).sat v) Set.univ)
      (SepAlg.star ((Std.ptValF l).sat v') Set.univ) :=
  (Fam.functional_iff_disjoint_frames _).mp (Std.ptValF_functional l) v v' ne

#check Pool.Fill.ctxEq_functional_union
#print axioms Pool.Fill.ctxEq_functional_exists
#check Machine.out_run_exhale_bot

#print axioms Pool.Fill.ctxEq_exhale_bot

open SSA.Ref SSA.Std SSA.ContextsComparison.Feedback in
example :
    let ty := regTy empty (liftA (thr ℕ) Q)
    let l := regFill (CTm.app loop .unit)
    let r := regFill (CTm.app (give.ssubst loop) .unit)
    Pool.Fill.CtxEq (model ℕ).Mt (thr ℕ).sem ty ∅ l r ∧
      ¬ Pool.Fill.Equiv (model ℕ).Mt (thr ℕ).sem ty ∅ l r :=
  ⟨simulation_ctxEq, simulation_not_equiv⟩
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[port]: ../../../../../Silmaril/SSA/Krishnaswami
[api]: ../../../../../Silmaril/SSA/ParallelAudit/Thms.lean
[untracked]: ../../../../../Silmaril/SSA/ParallelAudit/Untracked/Thms.lean
[transfer]: ../../../../../Silmaril/SSA/ParallelAudit/Transfer/Thms.lean
[extend]: ../../../../../Silmaril/SSA/ParallelAudit/Extend/Thms.lean
[choice]: ../../../../../Silmaril/SSA/ParallelAudit/Choice/Thms.lean
[assoc]: ../../../../../Silmaril/SSA/ParallelAudit/Associate/Thms.lean
[shares]: ../../../../../Silmaril/SSA/ParallelAudit/Shares/Thms.lean
[tests]: ../../../../../Silmaril/SSA/ParallelAudit/Tests/Thms.lean
[select]: ../../../../../Silmaril/SSA/ParallelAudit/Select/Thms.lean
[witness]: ../../../../../Silmaril/SSA/ParallelAudit/Witness/Thms.lean
[observe]: ../../../../../Silmaril/SSA/ParallelAudit/Observe/Thms.lean
[div]: ../../../../../Silmaril/SSA/ParallelAudit/Divergence/Thms.lean
[release]: ../../../../../Silmaril/SSA/ParallelAudit/Release/Thms.lean
[mark]: ../../../../../Silmaril/Proofs/SSA/ParallelAudit/Release/Exhale.lean
[restore]: ../../../../../Silmaril/Proofs/SSA/ParallelAudit/Release/Map.lean
[holed]: ../../../../../Silmaril/Proofs/SSA/ParallelAudit/Release/Contexts.lean
[match]: ../../../../../Silmaril/Proofs/SSA/ParallelAudit/Release/Match.lean
[joined]: ../../../../../Silmaril/SSA/Krishnaswami/Par/Joined/Thms.lean
[retained]: ../../../../../Silmaril/SSA/RetainedNames/README.md
[plain]: ../../../../../Silmaril/SSA/RALockTranslation/README.md#agreement-for-whole-threads
[lift]: ../../../../../Silmaril/SSA/SafeTransfer/README.md
