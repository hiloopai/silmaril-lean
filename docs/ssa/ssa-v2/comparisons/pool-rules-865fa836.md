# Frame, fork and live stops at 865fa836

[Neel Krishnaswami](../../../../NOTICES/KrishnaswamiSSA/README.md)
proves **frame for a principal that cannot stop** and **fork with
both return and stop guarantees** in *ssa-v2* at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
Both are partial triples on runs of the sequentially consistent (SC)
pool. Neither requires a proof of nodewise safety.

## Which pool rule do I need?

The names in this table are Krishnaswami’s, in `SSA.SC.Pool` under
`lean/SSA/SC/Thread/`. The claims are in
`notes/concurrent/invariant-safety.md` §4 and `refinement.md` §§4.11–12.
`lean.md` in the same directory indexes the proofs.
W1 says the support of a product is the union of its factors’ supports.

| Goal | Source theorem and scope |
| --- | --- |
| J0. Use a triple halfway through a run | Under W1, `validRuns_iff_valid` in `PoolValidInv` reduces the triple to support of the tree and `Valid` at every named, fitting start with an eligible token. `Valid` requires `Ok` (fit, no local fault, support of the live trees) and `OkAt` at every reachable state. |
| J1. Add a frame | `ValidRuns.frame` in `PoolValidFrame` requires W1, equivariant formula interpretation, a compatible frame and **empty principal stop post**. The return post gains the frame. No separate bound on the frame’s names is needed. |
| J2. Combine units | `Both.sound` in `PoolUnion` needs W1 and a proof that each side’s invariant implies `Ok`. `ValidRuns.sound_two` in `PoolFork` builds the two readings from named, fitting starts, compatible tokens, at most the two named threads and an empty outbox, under the machine laws below. |
| J3. Prove a fork triple | `ValidRuns.fork` in `PoolValidFork` needs support of the fork, a precise child precondition and a possible split. For **every** such split and fresh id, prove the child triple with empty return post and the declared stop formula, and the parent triple after adding the matching handle. The conclusion keeps both parent posts. |

For J3 and `ValidRuns.sound_two`, assume W1, persistent actions, an
equivariant machine that invents no names, and equivariant formula
interpretation. J1 leaves framing a **stopping** principal open. The
framed part must satisfy the token formula and can pass to whoever
joins the thread. Changing that formula can also change the handle.

## What does the union of two pools guarantee?

Krishnaswami’s `Both` follows two readings of the same pool. Each
reading treats some threads as part of the observer. No thread or
result can be on the observer side in both readings. The predicates
on the two active sides can differ, so the fork proof can track a
parent that may return and a child that must leave its part at stop
if it finishes.

Silmaril’s independent [`FreeQ.union` and `FreeQ.of_cover`](no-fault.md)
also rule out faults. Given W1 and a known pool, the cover proof can
choose a different split for every id. It tests an outbox post for
each id, including results already present. With `only t Post`, only
the principal `t` may have a result. What about its part at a live stop?

Use [`SSA.Refinement.PrincipalStops`][api] for the exact comparison.
Fix the pool state and observer. At each knowledge set `K`,
`partsAt` collects the parts held by `t` at a reachable stop node,
before any step deposits the part. The empty run counts.

- `okAt_iff` identifies Krishnaswami’s `Pool.OkAt` along these runs
  with `FreeQ (only t Post)` and the inclusions `partsAt … K ⊆ Sp K`.
- `initial_token` bounds every such part by the original run token
  if the id was known initially and the runs are fault-free.
  By `okAt_iff_of_token`, it suffices that this token’s meaning lies
  in the stop post at every larger knowledge set. Eligibility
  (`StopOk`) gives the reverse inclusion. An absent token rules
  out a live stop altogether.
- `okAt_iff_univ` needs no knowledge premise. An unrestricted stop
  post makes the two checks equivalent at this state.

These are independent Silmaril proofs. They need neither monotonicity
nor the support law W1. Keep the state fixed when using them.
Under W1, at a known, fitting state with a named observer,
[`Sound.of_known`](../../../../tests/ssa/krishnaswami/RunsCompatibility.lean)
supplies the extra fit and support checks in J0.
In a tree triple, changing `Sp` can change the eligible starts.

For two different programs see [transfer of stop guarantees](stop-transfer.md).
Even equality with the joint deadlock test can hide how many names
are known when the principal stops.

### Changing a thread

For two replacements (P3), Krishnaswami’s `ShowsLeS.poolLe₂` asks for
`Sound` of the initial and intermediate pools. `poolLe₂_valid`
uses validity of the new first and old second thread to supply the
intermediate invariant in the two-thread, empty-outbox case. These
theorems compare four observations. For a larger pool the notes warn
that a new stop can enable a third thread to fault.

Silmaril’s [`Order.poolLe₂`][replace] starts with a fault-free **final**
pool and comparisons on the no-fault domain. It derives fault freedom
of the other two pools and carries observations that factor through a
split. [`LeS.fork`][fork] compares **two** fork trees including joint
deadlock (P4). J3 gives a full triple for **one** tree.

## What can an atomic observation read?

Decision 68 in `notes/lab-assertions-fork.md` §9 adopts heap-only
observation. In `notes/concurrent/ra/cas.md` §8.2 item 9 the proof
owns a heap and a map of atomic cells. The machine sees the heap
with an empty cell map. These are three different conditions on an
observation family, in decreasing order of strength.

1. **Empty cells in every member.** Each accepted pair `(h, c)` has
   `c = ∅`.
2. **Krishnaswami’s `NoCell`.** If `(h, c)` is accepted for reply
   `x`, so is `(h, ∅)`. A family ignoring cells can accept nonempty
   maps and still pass.
3. **Preservation of replies.** Whenever a subresource witnesses
   `x`, some subresource of the heap alone witnesses `x`. The heap
   witness can change. For example, let the only reply accept the
   empty pair and pairs with both components nonempty. The empty
   witness always works, even though dropping just the cells from a
   nonempty pair fails the membership test.

`NoCell` preserves the same heap witness. Functionality then fixes
the reply. Functionality alone cannot supply a witness when a cell
is required. The proposed test is trivial for SC and step 1 of
release-acquire (RA). **At this revision it is a written premise** for
the atomic stage. Removing `observe` from the interface is a later
design question (`ra/later.md` §9).

Silmaril’s [mixed atomic safety proofs](mixed-safety.md) formalize
these conditions as `HeapOnly`, `NoCell` and `Visible`.
For functional families, `visible_iff` characterizes preservation
of all replies and faults. `aPart_observe` proves the typed rule
with `NoCell`. A functional test for the presence of a cell refutes
the unrestricted interface clause for this relation.

## Can SC validity rule out RA races?

In `notes/concurrent/ra/later.md` §8 Krishnaswami withdraws the proposed
separation. The [independent SC test](resource-bounds-5f29657e.md#why-the-read-before-join-fails)
shows a local fault just after fork, before the child writes. The
parent has given away the cell.

In [N5](../krishnaswami-runs.md#validity-and-the-pool-order) the
parent joins **before** reading. Run validity gives the cell back
with its original zero. Nodewise safety fails for that precise post
because the join annotation admits other values. This explains why
the safety-based RA theorem alone cannot settle the new claim.

For a step-1 `Over` model, choose the theorem by its starting point.

- [`SSA.RAV.safeD_poolTripleV`][view] uses nodewise safety at each
  initial heap with its names covered. It preserves the memory frame
  and gives a final view current for the main thread’s returned part.
- [`SSA.RAV.Over.poolTriple_of_triple`][triple] takes an SC scheduler
  triple **and** absence of RA faults from the specified current
  starts. It gives the triple on erased RA outcomes.
- **From SC run validity alone**, the closed-program proof is still a
  sketch in these notes. It would replace the safety field of
  `Pool.Rel` by a reachable pool invariant and maintain `CurAll`
  for live threads, free locks and stopped children. Absence of RA
  faults is the missing implication. Retaining the actual memory
  frame and the final current view needs an exit argument as well.

On the SC side, Silmaril’s [closed scheduler correspondence](closed-outcomes.md)
preserves the indexed post and excludes scheduler faults. Blocking
equals joint deadlock when every defined action has an outcome (I0).
In general, a reachable action with an empty outcome set can also
block. See `Related.blocked_iff` (P5) and `subset_iff` (P6).
The RA sketch gives no order on atomic programs or open RA observers.

## Other consequences of decision 67

The source still asks for safety on both sides of `LeS`. It lists
sequencing with live children (J4), forgetting names (J5) and loops
(J6) as further work. Synchronization, joint-deadlock congruence and
closed scheduler adequacy belong to the proposed change of order.
For the separate Silmaril results use these comparisons.

- [Graded run judgments](graded-run-validity.md) keep the action laws
  and equality-rule restrictions explicit. [Krishnaswami’s H3](../krishnaswami-runs.md#validity-and-the-pool-order)
  uses safety below the comparison. [Transfer on the no-fault
  domain](stop-transfer.md) works for fixed posts. Under W1, an
  independent return post and a reflecting stop post also suffice.
  Growth alone fails for either post.
- [G4](open-lock.md) gives exact share conditions for the two lock
  comparisons. [N7 and N8](natural-order.md) distinguish divergence,
  run-valid results and the posts attainable by reannotation.

### Continue after reordering a fork

Silmaril proves [fork-past](reorder.md) and [J4 with live children](run-bind.md)
independently. To combine them, take `early` with the fork first
and `late` with the parent’s local prefix first. Check totality
of the prefix on the parent part of **every** admissible split
and fault freedom and support of both composites. Under the
machine laws above, `Reorder.fork_past` gives `order` below.

Use the direction `late ≤ early` to recover the fixed intermediate
post. Then extend the initial reservation by the names of both
the returned value and its part to check the continuation. The final post may
depend on knowledge. This gives a triple for the rewritten sequence
without claiming a general congruence for bind.

Save the example for the token machine as `Continue.lean`.

```sh
lake build --wfail +Silmaril.SSA.Refinement.RunBind.Thms \
  +Silmaril.SSA.Refinement.StopTransfer.Thms \
  +Silmaril.SSA.Refinement.Observations.Examples.Thms
lake env lean -DwarningAsError=true Continue.lean
```

```lean
module
import Silmaril.SSA.Refinement.RunBind.Thms
import Silmaril.SSA.Refinement.StopTransfer.Thms
import Silmaril.SSA.Refinement.Observations.Examples.Thms

open SSA SSA.Refinement Nom Pool Machine.DetCounter Observations.Examples
attribute [local instance] parts tokens

-- For fork-past, use the two comparisons returned by Reorder.fork_past.
example {early late : Program} {D : Finset ℕ} {k : PUnit → Program}
    {Mid : Set (PUnit × Part ℕ World PUnit)}
    {Post : Finset ℕ → Set (PUnit × Part ℕ World PUnit)}
    (order : NoFault.EquivS (mach ℕ) sem (fun _ => ∅) D early late owned)
    (start : ValidRuns (mach ℕ) sem (fun _ => Mid) (fun _ => ∅) D early owned)
    (hk : FunSupports (↑D : Set ℕ) k)
    (next : ∀ x r, (x, r) ∈ Mid →
      ValidRuns (mach ℕ) sem Post (fun _ => ∅) (D ∪ supp x ∪ supp r) (k x) r) :
    ValidRuns (mach ℕ) sem Post (fun _ => ∅) D (late.bind k) owned :=
  RunBind.bind_fixed tok_w1 mach_persAct mach_equivariant mach_noInvent
    sem_equivariant hk (StopTransfer.fixed_down order.2 start) next
```

## Check the difference at a live stop

In this fitting start the principal is already at a stop with a
nonempty part. The token allows it, the outbox stays empty and the
stop post fails. Save the example as `Client.lean`.

```sh
lake build --wfail +Silmaril.SSA.Refinement.PrincipalStops.Thms \
  +Silmaril.SSA.Refinement.NoFault.Bridge.Results.Thms \
  +Silmaril.SSA.Refinement.NoFault.Examples.Thms
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh Silmaril.SSA.Refinement.PrincipalStops.Thms
```

```lean
module
import Silmaril.SSA.Refinement.PrincipalStops.Thms
import Silmaril.SSA.Refinement.NoFault.Bridge.Results.Thms
import Silmaril.SSA.Refinement.NoFault.Examples.Thms

open SSA SSA.Refinement Pool NoFault PrincipalStops
open Observations.Examples NoFault.Examples Machine.DetCounter SepAlg
open scoped ProdAlg
attribute [local instance] Observations.Examples.parts Observations.Examples.tokens

-- The token admits every part, but the stop post allows only the empty part.
example :
    let u := ({0, 1}, Cfg.one Tbl.nil 0 deposit owned (some PUnit.unit), PUnit.unit)
    FreeQ (mach ℕ) anyPart (only 0 (fun _ => ∅)) idle u ∧
      ¬ (∀ v, (sys (mach ℕ) anyPart idle).Reach u v →
          OkAt (mach ℕ) anyPart (fun _ => ∅) (fun _ => {emp}) 0 v.1 v.2.1) := by
  intro u
  obtain ⟨start, token, fit, _, _, _, eq, ne, _⟩ := stop_run
  have out := (domain_returns_iff.mp ⟨stop_gap.1, stop_gap.2.1⟩).2
  refine ⟨out idle _ _ _ _ _ (Finset.empty_subset _) start token fit, ?_⟩
  intro h
  have here : owned ∈ partsAt (mach ℕ) anyPart idle 0 u {0, 1} :=
    ⟨_, _, _, .refl _, FMap.val_single_self ..⟩
  exact ne (eq.trans ((okAt_iff.mp h).2 _ here))
```

The six commits since [`5f29657e4c03b9bd407e591ba9a912bad3c82c35`](resource-bounds-5f29657e.md)
add four Lean modules, edit four, and change the layout guide and
six of the 45 notes. The Git trees are
`6c5fd274fe5b16ba9514de9b877f692c7812712b` for `lean/` and
`66d18debf449f280516becc3b31c61401f40ed4c` for `notes/`.

[api]: ../../../../Silmaril/SSA/Refinement/PrincipalStops/Thms.lean
[replace]: ../../../../Silmaril/SSA/Refinement/NoFault/Bridge/Pullback/Thms.lean
[fork]: ../../../../Silmaril/SSA/Refinement/NoFault/Bridge/Fork/Thms.lean
[view]: ../../../../Silmaril/SSA/Krishnaswami9BA/RA/PoolAdequacy/Thms.lean
[triple]: ../../../../Silmaril/SSA/KrishnaswamiDec16/RA/PoolAdequacy/Defs.lean
