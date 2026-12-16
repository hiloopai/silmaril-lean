# Two threads, from programs to observations

**[Neel Krishnaswami](../../../../../NOTICES/KrishnaswamiSSA/README.md)**, *ssa-v2*,
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Section numbers refer to `notes/lab-assertions-par.md`. A1–A6 refer to
`notes/concurrent/proofs-machine.md`. This index covers [Parallel](../assertions.md#parallel).
See [RA](ra.md) for §9. The [pinned proofs][par] are Krishnaswami's.
Linked companion topics are Silmaril additions. **New** below means
[`SSA.SeparationComparison`][api].

## Which reading of a program?

Claim | Evidence and qualification
---|---
§§1, 2.2, 10.11. Joining and spawning | The children bind their own exits. The pinned [Ref rules][ref] give `Der.par` a thread premise per child, partial mode and the scheduler effect. The continuation receives both results and their parts with the extra frame. `DerS` has no effect index. An open exit carries a residual thread. The historical list-of-processes reading and the proposed product effect for both constructors are superseded here.
§§1.3–4, 10.12. Sequential image | [SpawnLaws][spawn] `derive_ordered`, `derive_spawn_image` construct the stoup derivations from weakened premises with the indicated effect bound. `par_comm`, `par_total` are semantic rules. Equations read through the image alone cannot justify changing an execution. Under sound model/specification hypotheses, progress and inhale-free local threads, `serial_reg`, `serial_lab`, `serial_spawn`, `serial_spawn_valid_iff` compare actual closed computations, including loops and divergence. `serial_open_iff` also requires a returned leaf for every reachable residual child.
§§1.5, 6.2. **False** unrestricted read-only strengthening | `Machine.not_roInv_spawn` forces the initial part to be empty if the post requires both empty parent ownership and retention of that part. `spawn_ro` observes the unchanged total state. `DerS.roInv` applies to a lifted read-only thread. [Typed counterexample][spawn] `not_valid_inv` transfers the whole cell to a reader. The unsafe continuation assumes the false strengthening.
§§2.1, 10.1–5, 10.7. The scheduled tree implements a pair of threads | `PStep` steps either slot. Avoid initial supports and earlier binders. `Sched.exitsTo_inter_iff`, `divD_inter_iff`, [`faults_inter_iff`, `rename_div_iff`][spawn] compare name-restricted paired exits, possible divergence and reachable faults under equivariance and no invention. Fault overrides the outcomes. A blocked head has an empty reply set. `inter_not_monotone` refutes prefix monotonicity. `Heap.supp_eq` includes stored pointers even after free.
§§6.1, 6.3–5. **False** serialization or congruence from fixed heaps alone | [InhalePar][inhale] `par_seq_fails` gives a free/havoc exit unavailable in the havoc-first order. `par_not_congr` contrasts two tests equal on every fixed frame of the empty part. A peer moves ownership between two distinct cells. Only separate tests can exit. These are raw pool claims. [`Havoc.not_agree`, `Inhale.inter_out_ne`][spawn] separate scheduler outcomes. The joint test blocks without fault or divergence.

## Moving frames

A frame is the part held by the peer and the external resource. `room h`
is the set of frames that can join with `h`. W1 distributes support over
a join. I8 rules out invention of free names.

Claim | Evidence and qualification
---|---
§§6.4, 7.2, A1–2. Move steps and reconstruct a pool | `persInv_acts` uses fault freedom on the part, W1 and persistent actions. A moved step needs both endpoint parts to fit and its binders to avoid the frame. `localInv_acts` derives the second fit. Determinate exhale and functional observe are local. Inhale can block. `PExits.along`, `AExits.pool`, `PDiv.shows` and its three converses project/reconstruct. [MergeRuns][merge] `poolExits_iff`, `poolDiv_iff`, `poolFault_iff` permit a faulting frame-preserving side beside a persistent peer.
§7.2(c). Partial correctness of a pair | `par_triple` splits each exit into parts satisfying the two posts and preserves the external frame. Require both triples, persistent invariants and a known set covering both post supports. `par_triple_ghost` adds safety at every reachable pair for admissible ghost actions under W1. Blocking inhale is allowed.
§7.1, A3. **New** complete sequence tests | [Frames][frames] `runs_branch_iff` preserves the residual and both sets of made names. `exits_branch_iff`, `covers_branch_iff`, `divAt_branch_iff`, `fault_branch_iff` use a finite prefix at exactly the original known set. `infs_branch_iff` uses one branch with infinitely many marked moves. `refAlong_iff_lines`, `agreeAlong_iff_lines` require move labels, including names and marks. Faults are separate from these four comparisons.
§7.3, A3(a). **Repair** for known names | **New** [`named_line_no_fresh`][named] shows why rigid named lines miss fresh moves. `refNom_iff_orbits`, `agreeNom_iff_orbits` close each edge under permutations fixing the same initial bound D. Adjacent edges must meet at the same actual state. `threadEnv_named` and `par_congr_nom` use equivariance, I8, W1, three persistent invariants, a split and D covering the comparison bound, peer and whole.
A3(b,c). Sequencing and loops | `AgreeNom.bind` knows both prefixes, both continuations and the initial part. Require continuation agreement at every `AExit`, adding result and part support. `AgreeNom.dagger` requires supported bodies and invariant restoration on every left back edge. Both use equivariance, I8 and W1. The examples below refute unrestricted agreement. See [RA][ra] for one-way refinement.
§§6.4, 7.4, 10.12, A6. When fixed frames suffice | `par_agree` compares all fixed frames beside a local peer. **New** `last_frame_iff` moves the environment first on finite runs when room grows, environment names avoid the initial part and thread binders avoid the final frame. `PDiv.split`, `LocalInv.exits_or_diverges`, `PersInv.diverges_after` justify `Sched.out_inter_seq` with the unblocked local thread first. [FixedFrame][fixed] uses equality at the initial whole when both alternatives are local and never blocked. `Token.strict` distinguishes moving-frame tests from all such two-thread outcome tests.
§7.5, A4. Delete or insert a middle part | [MergeRuns, #12480][merge] `drop_iff` requires the middle room inside **one** neighbor's room. `insert_iff` requires the **intersection** of endpoint rooms inside the middle. These are sharp over all finite frame lists. `Trace.replace` requires an executable mobile replacement and compatible name totals. `Atom.inter` handles arbitrary faulting or divergent continuations after name-free steps with fixed residuals. `countdown_not_infs` rules out inferring one infinite run from separately realizable prefixes.
§§8.1–8.8. A lock can return the same hidden pointer twice | [RetainedNames][known] `TwoReads.local_faults`, `shared_faults` expose the fault after release and reacquisition. `project_step`, `pool_reaches`, `inter_triple_supported` retain knowledge on release, require local triples for every initial known set, designated transfers, persistent ordinary actions and common finite support. `roundTrip_ne_ret` rules out erasing the transfer unconditionally.

### Why the known-name hypothesis matters

**New counterexamples** for A3(b,c) use the existing
[RAMovingFrame enumeration](../../../../../Silmaril/SSA/RAMovingFrame/README.md).
[`Unrestricted.temporary_agree`][unrestricted] proves both directions of
agreement for return versus copying and immediately joining a view, when
the returned names belong to the initial part. The proof adapts Krishnaswami's
`Returns.show`. The intermediate copy keeps every original name and can
only reduce the set of compatible frames.

In `bind_failure`, a common continuation consumes a second view.
A labelled sequence can then request every name outside the initial bound.
The longer run has already reserved one of them. This separates **infinite
marked moves** even when the bound includes any prescribed finite set.
`dagger_failure` gives safe, supported bodies agreeing in both directions
and restoring the invariant on back edges. The loops agree under
`AgreeNom` and fail `AgreeAlong`. This realizes the name-enumeration
obstruction in the RA signature. It does not require a heap action
mentioning a name solely to reserve it.

## Equations in §7.6 and A5

Use the `agreeNom_*` theorems with their name bounds. The following
groups identify the substantive premises beyond equivariance, I8 and W1
where used. W2 permits freshening one part while preserving compatibility.

Equation group | Evidence
---|---
Names, weakening and observation | [GhostAlong, GhostAlongNew, GhostAlongComm][par]. `new_discard`, `new_comm` with an enabled persistent action, `new_inhale` for an equivariant surjection and empty resources. `observe` needs functionality and an owned witness. `exhale_weaken` needs inclusion and a determinate weaker family.
Transfers | `inhale_inhale` exchanges replies in fixed slots. `exhale_exhale` requires two separate owned witnesses and determinacy. [GhostAlongPeak, GhostAlongHavoc][par] use W2. Cancellation needs availability in every relevant frame, coverage and determinate removal. Absorption and idempotence require ownership and determinate families, with entailment for absorption.
Heap | [Std.HeapAlong][heap] proves read, write-same, write-write, write-free, alloc-write, alloc-free, alloc-new, read-observe, free-exhale, write-havoc and havoc-free. Equality of these four moving observations does not by itself compare faults.
Havoc across an action | **New** [`commute_havoc`, `havoc_past`][havoc] require an enabled separate local nonblocking action, a determinate owned family and supported continuation. Single exchange needs `NoRelease`. Repeated havoc absorbs even across release under W2. [`std_commute_havoc`, `std_havoc_past`][std] cover allocation, with free allowed for absorption. `alloc_cross_havoc` returns the fresh address.
**False** exhale-inhale, write-refill, havoc-write | **New** [`ref_return_room`, `release_failures`][release] use finite cover after the first release, even with identical old and new values. [Typed regions][typed] and [`valley_trace`, `refill_ne_write`][merge] show the interference before and after a peer gives back the cell.

**Effects, §§7.6, 11.2.** [`HeapInterference.discard`][typed] refutes
discard based on fixed-frame read-only behavior. In the later [thread
rules][psi], `psiRo_discard` uses named read-only behavior and absence
of divergence on the part. Duplication uses the same named predicate
without the termination premise. Both need support, equivariance, I8
and W1. `psiRo_of_agreeNom` and `psiDet_of_agreeNom` require framed
fault freedom as well as framed named agreement. See the [concurrent
laws](../concurrent.md#laws) for iteration and the remaining questions.
For the heap equations on exact RA stores, see [the six tests](ra.md#the-six-heap-equations-at-exact-stores).

## Open regions and limits

In §§10.6–11, `race` stops on the **right** return. `race_bind` resumes
the finitely supported left residual. `Safe.seqS`, `Safe.join2` and
`Safe.iterS` retain its resources. `DerS.sound` needs equivariance,
I8, W1, W2, valid action specifications and sound equation axioms.
`DerS.close_triple` gives partial correctness after joining the residual.

`inter_assoc_le/ge` reassociate nested pairs up to scheduler simulation.
`race_join2_le/ge` compare racing two joined, finitely supported
children with racing them successively. `seqS_assoc` uses mutual
simulation of results and residuals.
`Le.exits` and `Le.faults` transfer observations forward with equivariance
and supported targets. `Le.safe` transfers safety backward with suitable
posts. [SpawnLaws][spawn] adds constructor congruence, iteration and
shared safety. `choice_divergence` refutes divergence preservation.
`escape_out_ne` distinguishes open from closed results. **Open** are a
full divergence-sensitive equational calculus for escaping children and
a compositional translation into the later lock calculus. `fork_terms`
handles one boundary. No fairness or maximal contextual order is implied.

## Public client

Build with `lake build --wfail +Silmaril.SSA.SeparationComparison.Thms`.
Save this as `Client.lean` and run `lake env lean -DwarningAsError=true Client.lean`.

```lean
import Silmaril.SSA.SeparationComparison.Thms
open SSA SSA.SeparationComparison
#check agreeNom_iff_orbits
#check MergeRuns.poolFault_iff
#print axioms alloc_cross_havoc
example (n : Finset ℕ) :
    ¬ (SSA.Std.model ℕ).Mt.RefNom n
      (MergeRuns.refillCell 42 (.num 7)) (SSA.Std.writeT 42 (.num 7))
      (Heap.single 42 (.num 7)) :=
  (release_failures 42 (.num 7) n).2.1
```

For the A3 counterexample, build
`lake build --wfail +Silmaril.SSA.SeparationComparison.Unrestricted.Thms`.

```lean
import Silmaril.SSA.SeparationComparison.Unrestricted.Thms
open SSA SSA.SeparationComparison.Unrestricted
#print axioms dagger_failure
example : ∃ (c d : Tree (raSig ℕ Unit).R Unit)
    (k : Unit → Tree (raSig ℕ Unit).R Unit) (h : RA.WStore ℕ Unit),
    (raW ℕ Unit).AgreeAlong c d h ∧ ¬ (raW ℕ Unit).AgreeAlong (c.bind k) (d.bind k) h := by
  obtain ⟨h, yes, no, _⟩ := bind_failure
  exact ⟨_, _, _, h, yes, no⟩
```

[unrestricted]: ../../../../../Silmaril/SSA/SeparationComparison/Unrestricted/Thms.lean
[api]: ../../../../../Silmaril/SSA/SeparationComparison/Thms.lean
[psi]: ../../../../../Silmaril/SSA/Krishnaswami/Thread/PsiRoLaws/Thms.lean
[par]: ../../../../../Silmaril/SSA/Krishnaswami/Par
[ref]: ../../../../../Silmaril/SSA/Krishnaswami/Ref/Spawn/Thms.lean
[inhale]: ../../../../../Silmaril/SSA/Krishnaswami/Model/InhalePar/Thms.lean
[spawn]: ../../../../../Silmaril/SSA/SpawnLaws/README.md
[frames]: ../../../../../Silmaril/SSA/SeparationComparison/Frames/Thms.lean
[named]: ../../../../../Silmaril/SSA/SeparationComparison/Named/Thms.lean
[merge]: ../../../ssa-merge-runs.md
[fixed]: ../../../ssa-fixed-frame.md
[known]: ../../../../../Silmaril/SSA/RetainedNames/README.md
[heap]: ../../../../../Silmaril/SSA/Krishnaswami/Std/HeapAlong/Thms.lean
[havoc]: ../../../../../Silmaril/SSA/SeparationComparison/Havoc/Thms.lean
[std]: ../../../../../Silmaril/SSA/SeparationComparison/Standard/Thms.lean
[release]: ../../../../../Silmaril/SSA/SeparationComparison/Release/Thms.lean
[typed]: ../../ssa-heap-interference.md
[ra]: ra.md
