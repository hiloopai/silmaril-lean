module

public import Silmaril.SSA.ThreadCounterexamples.Defs
import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms
import Silmaril.Proofs.SSA.ThreadCounterexamples.Turns
import Silmaril.Proofs.SSA.ThreadCounterexamples.Names

/-!
# Joining the original child or a fresh relay

New calculations on Neel Krishnaswami's scheduler. The first child
is still in the pool when the relay's identifier is chosen.
-/

namespace SSA.ThreadCounterexamples.Proofs

open Nom DeadlockOutcomes Ref SSA.Std ClosedPoolSafety

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

private abbrev Code (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :=
  Tree (thrSig 𝔸 (model 𝔸).sig).R (𝔸 × 𝔸)

private def finalJoin (a b : 𝔸) : Code 𝔸 :=
  Tree.node ⟨.inr .join, a⟩ fun _ => Tree.ret (a, b)

private def second (b : 𝔸) : 𝔸 ⊕ PUnit → Code 𝔸
  | .inl a => finalJoin a b
  | .inr _ => Tree.node ⟨.inr .join, b⟩ fun _ => stopped

private def first (proxy : Bool) : 𝔸 ⊕ PUnit → Code 𝔸
  | .inl b => if proxy then Tree.node ⟨.inr .fork, PUnit.unit⟩ (second b) else finalJoin b b
  | .inr _ => stopped

private theorem finish_tree {Γ : Ctx sig} (x b : Var Γ (.base .tid)) (γ : (model 𝔸).env Γ) :
    Tree.forget ((finish (𝔸 := 𝔸) x b).den γ) =
      finalJoin (𝔸 := 𝔸) ((model 𝔸).val (.var x) γ) ((model 𝔸).val (.var b) γ) := by
  unfold finish finalJoin
  erw [CTm.den_join, Tree.forget_node]
  refine congrArg (Tree.node _) ?_
  funext _
  simp only [CTm.den]
  erw [Tree.forget_ret, SSA.Std.val_pair]
  rfl

private theorem ids_main (proxy : Bool) :
    (closedPool (ids (𝔸 := 𝔸) proxy)).tree Thr.main =
      some (Tree.node ⟨.inr .fork, PUnit.unit⟩ (first (𝔸 := 𝔸) proxy)) := by
  rw [closed_main]
  congr 1
  unfold ids
  erw [CTm.den_fork, Tree.forget_node]
  refine congrArg (Tree.node _) ?_
  funext side
  cases side with
  | inr _ =>
    simp only [first, Sum.elim_inr, CTm.den, Tree.ret_bind]
    rfl
  | inl b =>
    cases proxy <;> simp only [first, Sum.elim_inl, relay, Bool.false_eq_true, ↓reduceIte]
    · erw [finish_tree, SSA.Std.val_var_z]
    · erw [CTm.den_fork, Tree.forget_node]
      refine congrArg (Tree.node _) ?_
      funext side'
      cases side' with
      | inl a =>
        simp only [second, Sum.elim_inl]
        erw [finish_tree, SSA.Std.val_var_s, SSA.Std.val_var_z, SSA.Std.val_var_z]
      | inr _ =>
        simp only [second, Sum.elim_inr, CTm.den_join, Tree.bind_node]
        erw [Tree.forget_node, SSA.Std.val_var_z]
        refine congrArg (Tree.node _) ?_
        funext _
        simp only [CTm.den, Tree.ret_bind]
        rfl

variable {M : Machine 𝔸 (model 𝔸).sig (Heap 𝔸)} {w : Heap 𝔸}
  {σ : St 𝔸 (model 𝔸).sig (𝔸 × 𝔸)} {a b : 𝔸}
  {o : Outcome (Res 𝔸 ((𝔸 × 𝔸) × Heap 𝔸))}

private theorem last_join (h : Two σ a (finalJoin a b) stopped) (ho : o ∈ pool M σ w) :
    o = .exit (Res.mk ∅ ((a, b), w)) := by
  obtain ⟨τ, hs, ht, _, hr⟩ := h.joined ended_stopped ho
  exact done_result (alone_done hs ht) hr

/-- At the second fork, main waits and only the relay can take a turn. -/
private theorem relay_join
    (h : Two σ b (Tree.node ⟨.inr .fork, PUnit.unit⟩ (second b)) stopped)
    (hab : a ≠ b)
    (ho : o ∈ pool M ((σ.setTree Thr.main (finalJoin a b)).addThr a (second b (.inr PUnit.unit))) w) :
    o = .exit (Res.mk ∅ ((a, b), w)) := by
  let τ := (σ.setTree Thr.main (finalJoin a b)).addThr a (second b (.inr PUnit.unit))
  have hm : τ.tree Thr.main = some (finalJoin a b) := by
    rw [show τ.tree Thr.main = (σ.setTree Thr.main (finalJoin a b)).tree Thr.main from rfl]
    exact set_cont h.main (.inl a)
  have ha : τ.tree (.inl a) = some (Tree.node ⟨.inr .join, b⟩ fun _ => stopped) :=
    St.tree_addThr_self _ _ (cont_support h.main (.inr PUnit.unit))
  have hb : τ.tree (.inl b) = some stopped := by
    unfold τ
    rw [St.tree_addThr_of_ne (by simp [Ne.symm hab]), St.tree_setTree_of_ne (by simp [Thr.main])]
    exact h.child
  have ma : τ.mode a = some .joinable := St.mode_addThr_self _ _ _
  have mb : τ.mode b = some .joinable := by
    unfold τ
    rw [St.mode_addThr_of_ne (Ne.symm hab), St.mode_setTree, h.mode]
  have hs : τ.threads = insert (.inl a) (insert (.inl b) {Thr.main}) := by
    unfold τ
    rw [St.threads_addThr, St.threads_setTree, h.threads]
  have wait := St.joinWait_iff.mpr ⟨ma, _, ha, not_ended_join b _⟩
  have ready := St.joinReady_iff.mpr ⟨mb, _, hb, ended_stopped⟩
  have hu : ∀ j, τ.Enabled j → j = .inl a := by
    rintro j ⟨t, ht, he⟩
    have hi := St.mem_threads.mpr ⟨t, ht⟩
    rw [hs, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rfl
    · exact (he.1 (Option.some.inj (hb.symm.trans ht) ▸ ended_stopped)).elim
    · rw [Option.some.inj (ht.symm.trans hm)] at he
      exact (St.enabledT_join_iff.mp he wait).elim
  have hr := forced ha hu (.join ha ready) (turn_of_pos ha (stepNode_join _ _ _ _) ready) ho
  apply last_join (ho := hr)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [St.threads_dropThr, St.threads_setTree, hs]
    rw [Finset.erase_insert_of_ne (by simp [hab])]
    simp [Thr.main]
  · rw [St.tree_dropThr_of_ne (by simp [Thr.main]), St.tree_setTree_of_ne (by simp [Thr.main]), hm]
  · rw [St.tree_dropThr_of_ne (by simp [hab])]
    exact set_cont ha PUnit.unit
  · rw [St.mode_dropThr_of_ne hab, St.mode_setTree, ma]

private theorem id_results (proxy : Bool) (ho : o ∈ pool M (closedPool (ids proxy)) w) :
    ∃ a ∉ supp w, ∃ b ∉ supp w, (a = b ↔ proxy = false) ∧
      o = .exit (Res.mk {b, a} ((a, b), w)) := by
  have ht := ids_main (𝔸 := 𝔸) proxy
  have hs : (closedPool (ids (𝔸 := 𝔸) proxy)).threads = {Thr.main} := St.threads_init _
  obtain ⟨b, _, hb, _, hr, rfl⟩ := forced_fresh ht (St.enabledT_fork _ _) (only_main hs) (turn_fork ht) ho
  have h := forked ht hs b
  cases proxy
  · refine ⟨b, hb, b, hb, by simp, ?_⟩
    erw [last_join h hr, restrict, Res.nu_mk, Finset.union_empty, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
    rfl
  let σ := ((closedPool (ids (𝔸 := 𝔸) true)).setTree Thr.main (first true (.inl b))).addThr b stopped
  change Two σ b (Tree.node ⟨.inr .fork, PUnit.unit⟩ (second b)) stopped at h
  have hbσ : b ∈ supp σ := St.thr_dom_subset (supp_supports σ)
    (St.inl_mem_threads.mp (St.mem_threads.mpr ⟨_, h.child⟩))
  obtain ⟨a, haσ, ha, _, hr', rfl⟩ := forced_fresh h.main (St.enabledT_fork _ _)
    (h.only (St.not_enabledT_of_ended ended_stopped)) (turn_fork h.main) hr
  have hab : a ≠ b := fun e => haσ (e ▸ hbσ)
  refine ⟨a, ha, b, hb, by simp [hab], ?_⟩
  erw [relay_join h hab hr', restrict, Res.nu_mk, Finset.union_empty,
    Finset.singleton_union]
  rfl

public theorem ids_pool (hE : M.Equivariant) (hI : M.NoInvent) (proxy : Bool) (w : Heap 𝔸)
    (ha : a ∉ supp w) (hb : b ∉ supp w) (he : a = b ↔ proxy = false) :
    pool M (closedPool (ids proxy)) w = {.exit (Res.mk {b, a} ((a, b), w))} := by
  have all : ∀ o ∈ pool M (closedPool (ids proxy)) w,
      o = .exit (Res.mk {b, a} ((a, b), w)) := by
    intro o ho
    obtain ⟨c, hc, d, hd, hcd, rfl⟩ := id_results proxy ho
    erw [(private_pair_eq hc hd ha hb).mpr (hcd.trans he.symm)]
    rfl
  obtain ⟨o, ho⟩ := pool_nonempty (σ := closedPool (ids proxy)) (w := w) hE hI
  exact Set.Subset.antisymm all (Set.singleton_subset_iff.mpr (all o ho ▸ ho))

end
end SSA.ThreadCounterexamples.Proofs
