# Neel Krishnaswami’s SSA calculus at 418a92e

**Neel Krishnaswami** wrote the definitions and proofs in *ssa-v2* at
`418a92e2115fbe42c3517ba368f32d789c8cb00f` (16 December 2026).
Silmaril publishes this adaptation with his permission.
The [notice](../../NOTICES/KrishnaswamiSSA/README.md) and
[original guide](ssa-krishnaswami.md) cover attribution, references and
the unchanged pin `80df7eaef18731316a51ccf036a32b6eb662b033`.
The later `lean/` tree is `105c30b090a2698239c719d777f15ca69ae38ffb`.

## Release-acquire histories

These topics correspond to `lean/SSA/RA/<topic>.lean` and
`notes/concurrent/ra/model.md`. Start with the
[memory header](../../Silmaril/SSA/KrishnaswamiDec16/RA/Mem/Thms.lean).
The declarations live in `SSA`.

| Topic | Interpretation | Public API |
| --- | --- | --- |
| View | Pointwise order and join on finite timestamp maps | `RA.View.sup_le`, `RA.View.supp_subset_of_le` |
| Hist | A finite, nonempty history with positive timestamps. Permutations preserve the endpoints. | `RAV.Hist.firstTs_le_lastTs`, `RAV.Hist.lastTs_smul` |
| Mem | Erasure keeps each location’s last value. A split of the resulting heap lifts uniquely to a split of the given history memory. | `RAV.erase_ofHeap`, `RAV.erase_join`, `RAV.erase_split`, `RAV.erase_split_unique` |
| Can | Decompose an enabled scheduler step into the acting slot and its frame. | `Pool.can_fork_parts`, `Pool.can_release_parts` |

```lean
module
import Silmaril.SSA.KrishnaswamiDec16.RA.Mem.Thms

open SSA

example (h : RAV.Hist ℤ) : 0 < h.lastTs := h.lastTs_pos
example (h : Heap ℤ) : RAV.erase (RAV.ofHeap h) = h := RAV.erase_ofHeap h
```

## Safety, the scheduler and total correctness

Here RA means the history model of `notes/concurrent/ra/{model,logic,proofs,sc}.md`.
A stale read faults. A successful write replaces the history with a singleton
at a strictly larger timestamp. A read joins the stored view into the thread
view. Fork, join and lock operations also transfer views. Ordinary cells are
exclusive. This is a race-detecting model of ordinary memory. The proposed
atomic locations in `ra/later.md` are outside its action table.

[Over](../../Silmaril/SSA/KrishnaswamiDec16/RA/Over/Defs.lean)
packages the two machines, lifting and erasure, splitting, currency,
nominal laws and the action comparison. **`SSA.RAV.over` constructs it**
for histories over the standard heap machine with choice. The generic
proofs use those fields. Here and below the topic column names files in
`lean/SSA/RA/`. The declarations are in `SSA.RAV`.

| Claim | Topics and declarations | What is compared |
| --- | --- | --- |
| RA-M, L, A | Act, Cur, Over · `localAct`, `step_read_race`, `Over.step_erase_cur` | At a current view the action has the same erased outcomes as the sequentially consistent (SC) action. A view behind the last write may fault. |
| RA-C | Safe, Cons, SafeTot, ConsTot · `Over.rSafeD_iff`, `Over.rSafeDTot_iff` | Lift formulas and posts along erasure, with currency. The initial view is current on the owned memory. Its support and the memory’s support lie in the known names. Posts grow with those names. The SC side uses the revised release-precision rule. |
| Direct laws | SafeLaws, [SafeTotLaws](../../Silmaril/SSA/KrishnaswamiDec16/RA/SafeTotLaws/Thms.lean), ConsTotLaws | `RSafeDTot.bind` takes a supported continuation safe at each possible return and its new obligations. `frame` adds a fixed resource. `frame_sem` also needs growing views and a view-monotone frame predicate. `rSafeDTot_bot_iff` distinguishes the total and partial level modes. |
| RA-R, K | Sched, SchedNom, Inv, CurStep, Forward, Out, Closed · `RInv.forward`, `outR_fault_or`, `safeRet_outR_erase` | With no RA fault, erased exits and divergence agree. Closed return safety, supported initial resources and a current owned part discharge the no-fault premise. |
| RA-E | [PoolAdequacy](../../Silmaril/SSA/KrishnaswamiDec16/RA/PoolAdequacy/Thms.lean) · `Over.ctxEq_iff`, `safeRet_poolTripleTotal` | Programs with typed holes observe erased outcomes. Total triples separately exclude deadlock and divergence. An SC triple alone gives no guarantee against RA races. |
| RA-Q, X | Laws, ViewMono · `law_write_write`, `write_write_strict`, `write_not_det_example`, `not_rSafeD_view_mono_write` | A single write can finish earlier than two writes. Their erased results agree under currency. General history-sensitive safety need not persist when the initial view increases. |

```lean
module
import Silmaril.SSA.KrishnaswamiDec16.RA.ConsTotLaws.Thms
import Silmaril.SSA.KrishnaswamiDec16.RA.SafeTotLaws.Thms
import Silmaril.SSA.KrishnaswamiDec16.RA.PoolAdequacy.Thms

open SSA

noncomputable example : RAV.Over (Std.machD16 ℤ) (RAV.Mem ℤ) := RAV.over ℤ

#check RAV.Over.rSafeDTot_iff
#check RAV.RSafeDTot.frame_sem
#check RAV.Over.ctxEq_iff
```

The standard signature in `lean/SSA/Std/Sig.lean` now has a choice
action. `Std.SEOpD16`, `Std.sigD16`, `Std.machD16` and
`Ref.ModelD16` keep that change separate from the pinned signature.
`RA.SafeTotLaws` is present on disk at this revision even though
`lean/SSA.lean` does not import it.

## Thread equality and pools

The following results correspond to `notes/concurrent/{equations,theorems}.md`
and `lean/SSA/Thread/`. They use the existing `Rev` thread and pool relations.
Keep the distinction between an equality of pools and a derivation of a
judgment about source terms.

| Header | Result | Restrictions |
| --- | --- | --- |
| [PoolSloppyInf](../../Silmaril/SSA/KrishnaswamiDec16/Thread/PoolSloppyInf/Thms.lean) | `Machine.TEqRev.equivS` closes P7, including the infinite observations. | W1, persistent actions, machine and formula equivariance, no invention of names, monotone return and stop posts. No separate infinite-bridge premise. |
| PoolUnbridgeNode | `Pool.EquivSRev.not_piSafe` | Creating and destroying a lock can preserve pool equality while failing a node effect other than nonblocking. Pool equality need not transfer that effect. |
| PoolLawForkJoin, PoolLawForkFork | `Pool.EquivSRev.fork_join`, `.fork_fork` | Both sides must be return-safe. Joining immediately also requires `Tree.ChildStops`, meaning no return leaf below a child edge. |
| [PoolLawForkFirst](../../Silmaril/SSA/KrishnaswamiDec16/Thread/PoolLawForkFirst/Thms.lean) | `Pool.EquivSRev.fork_first` moves a local child before the parent’s work. | Child totality on **every** admissible split, local child actions, `ChildStops` for the parent body, both typings and the displayed machine laws. |
| PoolUnif2 | `Pool.LeRev.unif'`, `.unif`, `Pool.EquivRev.unif` | The reverse inclusion allows name loss. The forward one needs a supported invariant and `KeepsNames`. See the [counterexample](ssa-pool-uniformity.md). |
| FlipRo, `../Par/Flip` | `Machine.Sched.not_psiRo`, `.not_duplicate` | Two independent choices may disagree. Preserving the store alone does not justify identifying the two results. |

`ThreadLaws` supplies `Tree.ChildStops` and the fork and stop
continuations. `PoolTraces.Comparison` supplies the matching choice
and uniformity API, including `UnifHypRev`. The later loop proof uses
`LoopHypD16` and `BdryD16` for its own state relation and loop boundaries.

```lean
module
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyInf.Thms
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkFirst.Thms
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnif2.Thms

#check SSA.Machine.TEqRev.equivS
#check SSA.Pool.EquivSRev.fork_first
#check SSA.Pool.EquivRev.unif
```

## Choosing a calculus

Use the [pinned API](ssa-krishnaswami.md) for the original
rules and [the revised API](ssa-krishnaswami-revised.md) for the
precision change at release. Those definitions have the same meanings
after importing the new topics. To state a theorem about the later
terms, change the model, the term type **and** the judgment together.

| Source under `lean/SSA/` | December API in `SSA` | Consequence for clients |
| --- | --- | --- |
| Ref/Model, Std/Sig | `Sig.Flip`, `Ref.ModelD16`, `Std.SEOpD16.flip` | Supply a designated binary choice with the scheduler laws. |
| Conc/Term, Std/Eff | `Ref.CTmD16`, `Std.not_deterministic_flip` | Observation is the only ghost constructor. Choice uses an action. The standard effect of flip is specification-only, nonblocking, neither deterministic nor read-only. See the separate [executable fragment](ssa-exec-ghost.md). |
| Conc/Rules | `Ref.CDerD16.fork`, `.forkTotal`, `.det` | Prove precision on the inhabited precondition. A pure consequence of the full precondition may pass to the child. The determinism rule requires a nonblocking left side, a total deterministic nonblocking right side and the choice equation. |
| Conc/MetaRules, Conc/Sound | `Ref.CJudgD16.flag`, `Ref.CDerOnD16.sound` | Rules now have type `Bool → Ref.CRuleD16 → Prop`. Typings have flag false. The generated predicate checks each rule at the flag of its conclusion. |
| RA/Ghost, GhostBase, Typed | `RAV.overT`, `Ref.rValidRegT_iff`, `Ref.CJudgD16.rSafe_iff`, `Ref.CDerOnD16.sound_ra` | Compare both modes of region and label safety by lifting the interpreted assertions. `RSafe` of an equation gives safety of both sides. Equality needs a separate argument. |

These distinctions implement the changes in
`notes/concurrent/{ghost,syntax,equations}.md` and `ra/logic.md`.
In the generic soundness theorem the specifications and effect generators
must be valid. For enabled rules it asks for law validity, preservation
of effects by inner equality, determinism and the appropriate uniformity.
The theorem does not assume that all those obligations hold for all models.

```lean
module
import Silmaril.SSA.KrishnaswamiDec16.RA.Typed.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.ExampleLock.Thms

open SSA

#check Ref.CDerOnD16.sound_ra
#check RAV.overT

example (g : Heap ℤ) :
    ¬ (Std.modelD16 ℤ).M.withSched.Blocked (Std.run2D16 (𝔸 := ℤ)) g :=
  (Std.prog2_runsD16 g).2.2
```
