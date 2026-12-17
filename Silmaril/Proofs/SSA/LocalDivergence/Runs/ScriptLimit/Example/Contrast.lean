module

public import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Example.Defs
public import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildStart
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildTrees
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildTurns
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Facts
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Limit
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Word
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Recurrence.Spin

/-!
# One choice by a child changes whether a plan exists

Independent work on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (T5),
`8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ScriptLimit.Example

open Nom SepAlg Pool
open LockBudget (Config Stage Phase observer names run share system table scheduled)
open LockBudget.Child (Live Input invariant source target erase entry)
open scoped Pointwise ProdAlg

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

noncomputable section

namespace Proofs

open LockBudget.Proofs (pair pair_update pair_live launch_reach know_pair child_turn idle_eq
  idle_parent serve_eq extra_eq counting_no_infs Sender)

private theorem idle (o : Option (thr ℕ).Fml) : Stutters (LockBudget.run (.spend 0)) 2 emp o := by
  intro T g i B N σ st
  let a := Cfg.one T 2 (LockBudget.run (.spend 0)) emp o
  have root : i = 2 := Finset.mem_singleton.mp st.mem_pool
  subst i
  have head : a.pool.val 2 = some (LockBudget.run (.spend 0), emp) := FMap.val_single_self _ _
  have ht := head
  rw [idle_eq] at ht
  obtain ⟨_, _, b, _, _, _, j, act, k, _, e⟩ := st.base_inv ht
  rw [Detached.Proofs.flip_world act] at k
  have h := join_cancel k j.1
  rw [h] at e
  cases b <;> exact e.trans (Cfg.setThr_self head)

private theorem at_entry {D : Finset ℕ} {σ : Config} {s : Stage}
    (r : system.SReach (names, entry .extra, .wait) (D, σ, .wait)) (live : Live σ s) :
    Entry names (invariant ℕ) target erase (site D σ) := by
  have known := Known.reach Heap.w1 r.reach (LockBudget.Child.known .extra)
  have sound := (LockBudget.Child.sound .extra).reach r.reach
  have inD := (Cfg.supports_thr known.pool live.1).1
  refine ⟨reach_names r.reach, ?_, rfl, ?_, known, sound.here.fits⟩
  · exact supp_subset fun π fix => congrArg Sum.inr (fix 3 inD)
  change σ.pool.val 2 = some (Tree.dagger (LockBudget.Child.parent (fun _ => ())) (.inr ()), emp)
  rw [idle_parent]
  exact live.2.1

private theorem service (D : Finset ℕ) (fit : (pair .extra).Fitting) :
    system.Inf (D, (pair .extra).ready .serve, .wait) := by
  have inf : scheduled.Inf (D, (pair .extra).ready .serve, ⟨.wait, [], 0⟩) := by
    let P := fun t => ∃ V i, scheduled.Reach t (V, (pair .extra).ready .serve, ⟨.wait, [], i⟩)
    refine ⟨P, ⟨D, 0, .refl _⟩, ?_⟩
    rintro t ⟨V, i, path⟩
    obtain ⟨K, a, b, pre, mark, post⟩ := Sender.block fit serve_eq V i
    exact ⟨a, b, path.trans pre.reach, mark, K, i+1, post⟩
  exact (PoolTraces.replay LockBudget.named LockBudget.word).inf rfl inf

theorem contrast_at : ∃ D, Contrast D ((pair .extra).ready .serve) ((pair .extra).ready (.count 0)) := by
  obtain ⟨D, start, fit⟩ := launch_reach .extra
  let σ := (pair .extra).ready .serve
  have yes := start.tail (child_turn (know_pair start _) fit extra_eq true).step
  have no := start.tail (child_turn (know_pair start _) fit extra_eq false).step
  have live := pair_live .extra .serve
  have paused := pair_live .extra (.count 0)
  have e := at_entry yes live
  refine ⟨D, yes, no, (pair_update ..).symm, live, paused, e, at_entry no paused, ?_,
    Sender.many fit D 0, fun U => counting_no_infs U paused rfl⟩
  intro n
  exact Stutters.stream (v := site D σ) (idle _) live.2.1 e.known
    ((LockBudget.Child.sound .extra).reach (Sys.SReach.reach yes)) (service D fit) source erase n

theorem contrast : ∃ D good bad, Contrast D good bad :=
  contrast_at.imp fun _ h => ⟨_, _, h⟩

end Proofs
end
end SSA.Designated.SC.Std.ScriptLimit.Example
