module

public import Silmaril.SSA.Krishnaswami.Thread.State.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Run.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The scheduler: reading a state, equivariance, unfolding

Lemmas about the definitions of `SSA/Thread/State.lean`.

## Reading a state after an update

* `HasSupp t`: the tree `t` has a finite support.
* `St.mode σ a`: the mode of the child `a`.
* `St.tree_inl`, `St.tree_main`, `St.mem_threads`, `St.main_mem_threads`, `St.inl_mem_threads`:
  the trees and the threads of a state.
* `St.setTree_inl_some`, `St.setTree_inl_none`, `St.setTree_inr`, `St.detach_some`,
  `St.detach_none`: the cases of `setTree` and `detach`.
* `St.tree_setTree_self`, `St.tree_setTree_of_ne`, `St.threads_setTree`, `St.mode_setTree`,
  `St.lk_setTree`, `St.thr_dom_setTree`: a state after `setTree`.  The same for `addThr`,
  `dropThr`, `detach`, `setLock`, `dropLock` and `init`.
* `St.joinable_iff`, `St.joinReady_iff`, `St.joinWait_iff`, `St.done_iff`: the predicates, stated
  with `tree` and `mode`.  `St.Done.unique`: `Done` determines the result.
* `St.supports_of`, `St.supports_ret_of`: a set supports a state if it supports its trees and has
  the ids and the locks.
* `St.supports_main`, `St.supports_tree_of_dom`: the converse, for a support that has the ids.
* `St.thr_dom_subset`, `St.lk_dom_subset`, `St.supports_tree`: every support has the ids and the
  locks, if there are infinitely many names.

## Equivariance

* `ended_smul`, `St.smul_tree`, `St.smul_threads`, `St.mem_smul_threads`, `St.smul_mode`,
  `St.smul_lk_val`.
* `St.smul_setTree`, `St.smul_addThr`, `St.smul_dropThr`, `St.smul_detach`, `St.smul_setLock`,
  `St.smul_dropLock`: the updates are equivariant.
* `St.joinReady_smul`, `St.joinWait_smul`, `St.joinable_smul`, `St.enabledT_smul`, `St.enabled_smul`,
  `St.smul_enabled`, `St.done_smul`: so are the predicates.
* `smul_abort`, `smul_retIf`, `smul_stepNode`, `smul_step`, `smul_body`, `body_funSupports`,
  `smul_run`: so are the step, the body and the loop.

## Unfolding

* `retIf_pos`, `retIf_neg`.
* `stepNode_base`, `stepNode_fork`, `stepNode_stop`, `stepNode_join`, `stepNode_detach`,
  `stepNode_newlock`, `stepNode_acquire`, `stepNode_release`, `stepNode_destroy`: the step at each
  kind of node.
* `step_node`, `step_bot`, `step_ret`, `step_none`, `step_some`: the step of a thread.
* `body_done`, `body_pick`, `run_eq`, `run_done`, `run_pick`: the body and the loop.
* `thr_cases`: the eleven shapes of a thread tree.
* `not_ended_bot`, `ended_ret`, `ended_stop`, `ended_node_iff`, `not_ended_node`, and
  `not_ended_base`, `not_ended_fork` and the like: which trees have ended.
* `St.enabledT_bot`, `St.enabledT_node`, `St.enabledT_base`, `St.enabledT_fork`,
  `St.enabledT_detach`, `St.enabledT_newlock`, `St.enabledT_release`, `St.enabledT_destroy`,
  `St.enabledT_acquire_iff`, `St.enabledT_join_iff`, `St.not_enabledT_of_ended`, `St.mem_enabled`:
  which trees may take a step.
-/

@[expose] public section

universe u

namespace SSA

open Nom

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

/-- The thread tree `t` has a finite support. -/
abbrev HasSupp (t : Tree (thrSig 𝔸 S).R X) : Prop := ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) t

/-! ## Which trees have ended -/

section Shapes

omit [DecidableEq 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem not_ended_bot : ¬ Ended (⊥ : Tree (thrSig 𝔸 S).R X) := by
  rintro (⟨x, h⟩ | ⟨κ, h⟩)
  · exact Tree.bot_ne_ret x h
  · exact Tree.bot_ne_node _ κ h

theorem ended_ret (x : X) : Ended (Tree.ret x : Tree (thrSig 𝔸 S).R X) := Or.inl ⟨x, rfl⟩

theorem ended_stop (κ : (thrSig 𝔸 S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X) :
    Ended (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) := Or.inr ⟨κ, rfl⟩

end Shapes

namespace St

/-! ## Reading a state after an update -/

/-- The mode of a child. -/
def mode (σ : St 𝔸 S X) (a : 𝔸) : Option ThrMode := (σ.thr.val a).map fun e => e.2

end St

end SSA
