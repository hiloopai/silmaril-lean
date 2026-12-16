module

public import Silmaril.SSA.ThreadCounterexamples.Defs
import Silmaril.Proofs.SSA.ThreadCounterexamples.Turns

/-!
# A shared lock held across a join

New calculations on the pool for the two closed instances of
Neel Krishnaswami's proposed shared acquire–release rule.
-/

namespace SSA.ThreadCounterexamples.Proofs

open Nom DeadlockOutcomes Ref SSA.Std ClosedPoolSafety

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

private abbrev Code (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :=
  Tree (thrSig 𝔸 (model 𝔸).sig).R PUnit

private def cleanup (ℓ : 𝔸) : Code 𝔸 :=
  Tree.node ⟨.inr .release, ℓ⟩ fun _ =>
    Tree.node ⟨.inr .destroy, ℓ⟩ fun _ => Tree.ret PUnit.unit

private def branches (take : Bool) (ℓ : 𝔸) : 𝔸 ⊕ PUnit → Code 𝔸
  | .inl a => Tree.node ⟨.inr .join, a⟩ fun _ => cleanup ℓ
  | .inr _ => if take then Tree.node ⟨.inr .acquire, ℓ⟩ fun _ =>
      Tree.node ⟨.inr .release, ℓ⟩ fun _ => stopped
    else stopped

private def start (take : Bool) (ℓ : 𝔸) : Code 𝔸 :=
  Tree.node ⟨.inr .acquire, ℓ⟩ fun _ => Tree.node ⟨.inr .fork, PUnit.unit⟩ (branches take ℓ)

private theorem shared_main (take : Bool) :
    (closedPool (shared (𝔸 := 𝔸) take)).tree Thr.main =
      some (Tree.node ⟨.inr .newlock, PUnit.unit⟩ (start (𝔸 := 𝔸) take)) := by
  rw [closed_main]
  congr 1
  simp only [shared, CTm.den_newlock, CTm.den_acquire, CTm.den_fork, CTm.den_join,
    CTm.den_release, CTm.den_destroy]
  erw [Tree.forget_node]
  refine congrArg (Tree.node _) ?_
  funext ℓ
  unfold start
  erw [Tree.forget_node, SSA.Std.val_var_z]
  refine congrArg (Tree.node _) ?_
  funext _
  erw [Tree.forget_node]
  refine congrArg (Tree.node _) ?_
  funext side
  cases side with
  | inl a =>
    simp only [branches, cleanup, Sum.elim_inl, CTm.den, Model.val]
    erw [Tree.forget_node, SSA.Std.val_var_z]
    refine congrArg (Tree.node _) ?_
    funext _
    erw [Tree.forget_node, SSA.Std.val_var_s, SSA.Std.val_var_z]
    refine congrArg (Tree.node _) ?_
    funext _
    erw [Tree.forget_node]
    refine congrArg (Tree.node _) ?_
    funext _
    erw [Tree.forget_ret]
  | inr _ =>
    cases take <;> simp only [branches, borrower, Bool.false_eq_true, ↓reduceIte, Sum.elim_inr,
      CTm.den_acquire, CTm.den_release, Tree.bind_node]
    all_goals simp only [CTm.den, Tree.ret_bind]
    · rfl
    · erw [Tree.forget_node, SSA.Std.val_var_z]
      refine congrArg (Tree.node _) ?_
      funext _
      erw [Tree.forget_node]
      rfl

variable {w : Heap 𝔸} {σ : St 𝔸 (model 𝔸).sig PUnit} {ℓ b : 𝔸}
  {o : Outcome (Res 𝔸 (PUnit × Heap 𝔸))}

private theorem clean_exit (ht : σ.tree Thr.main = some (cleanup ℓ))
    (hs : σ.threads = {Thr.main}) (hl : σ.lk.val ℓ = some .held)
    (ho : o ∈ pool (model 𝔸).M σ w) : o = .exit (Res.mk ∅ (PUnit.unit, w)) := by
  unfold cleanup at ht
  have ho' := forced ht (only_main hs) (.release ht hl)
    (turn_of_pos ht (stepNode_release _ _ _ _) hl) ho
  let τ := (σ.setTree Thr.main
    (Tree.node ⟨.inr .destroy, ℓ⟩ fun _ => Tree.ret PUnit.unit)).setLock ℓ .free
  have ht' : τ.tree Thr.main = some (Tree.node ⟨.inr .destroy, ℓ⟩ fun _ => Tree.ret PUnit.unit) :=
    set_cont ht PUnit.unit
  have hs' : τ.threads = {Thr.main} := hs
  have hl' : τ.lk.val ℓ = some .free := by simp [τ, St.lk_setLock]
  have ho'' := forced ht' (only_main hs') (.destroy ht' hl')
    (turn_of_pos ht' (stepNode_destroy _ _ _ _) hl') ho'
  apply done_result (ho := ho'')
  exact alone_done hs' (set_cont ht' PUnit.unit)

private def expected (take : Bool) (w : Heap 𝔸) : Outcome (Res 𝔸 (PUnit × Heap 𝔸)) :=
  if take then .deadlock else .exit (Res.mk ∅ (PUnit.unit, w))

private theorem after_fork (take : Bool)
    (h : Two σ b (branches take ℓ (.inl b)) (branches take ℓ (.inr PUnit.unit)))
    (hl : σ.lk.val ℓ = some .held) (ho : o ∈ pool (model 𝔸).M σ w) :
    o = expected take w := by
  cases take
  · obtain ⟨τ, hs, ht, hlock, hr⟩ := h.joined ended_stopped ho
    exact clean_exit ht hs (by rw [hlock, hl]) hr
  have hw : σ.JoinWait b :=
    St.joinWait_iff.mpr ⟨h.mode, _, h.child, not_ended_acquire ℓ _⟩
  have hc : ¬ σ.EnabledT (branches true ℓ (.inr PUnit.unit)) :=
    fun e => St.enabledT_acquire_iff.mp e hl
  have hn : ∀ i, ¬ σ.Enabled i := by
    intro i e
    rw [h.only hc i e] at e
    obtain ⟨_, ht, he⟩ := e
    rw [Option.some.inj (ht.symm.trans h.main)] at he
    exact St.enabledT_join_iff.mp he hw
  have nd : ¬ ∃ x, σ.Done x := by
    rintro ⟨_, hd⟩
    exact not_ended_join b _ ((St.done_iff.mp hd).2 _ _ h.main)
  rw [disabled_only nd hn] at ho
  exact ho

private theorem restrict_expected (take : Bool) (hb : b ∉ supp w) :
    restrict {b} (expected take w) = expected take w := by
  cases take
  · simp only [expected, Bool.false_eq_true, ↓reduceIte, restrict, Res.nu_mk, Finset.union_empty]
    congr 1
    apply Res.mk_congr
    intro y hy
    have hz : supp (𝔸 := 𝔸) PUnit.unit = ∅ :=
      Finset.subset_empty.mp (supp_subset (fun _ _ => rfl))
    rw [supp_prod, hz, Finset.empty_union] at hy
    have hn : y ≠ b := fun he => hb (he ▸ hy)
    simp [hn]
  · rfl

private theorem after_newlock (take : Bool) (hs : σ.threads = {Thr.main})
    (ht : σ.tree Thr.main = some (start take ℓ)) (hl : σ.lk.val ℓ = some .free)
    (ho : o ∈ pool (model 𝔸).M σ w) : o = expected take w := by
  unfold start at ht
  have ho' := forced ht (only_main hs) (.acquire ht hl)
    (turn_of_pos ht (stepNode_acquire _ _ _ _) hl) ho
  let t : Code 𝔸 := Tree.node ⟨.inr .fork, PUnit.unit⟩ (branches take ℓ)
  let τ := (σ.setTree Thr.main t).setLock ℓ .held
  have ht' : τ.tree Thr.main = some t := set_cont ht PUnit.unit
  have hs' : τ.threads = {Thr.main} := hs
  unfold t at ht'
  obtain ⟨a, _, hw, _, hr, rfl⟩ := forced_fresh ht' (St.enabledT_fork _ _)
    (only_main hs') (turn_fork ht') ho'
  have he := after_fork take (forked ht' hs' a) (by simp [τ, St.lk_setLock, St.lk_addThr,
    St.lk_setTree]) hr
  rw [he, restrict_expected take hw]

public theorem shared_pool (take : Bool) (w : Heap 𝔸) :
    pool (model 𝔸).M (closedPool (shared take)) w =
      {if take then .deadlock else .exit (Res.mk ∅ (PUnit.unit, w))} := by
  have ht := shared_main (𝔸 := 𝔸) take
  have hs : (closedPool (shared (𝔸 := 𝔸) take)).threads = {Thr.main} := St.threads_init _
  have all : ∀ o ∈ pool (model 𝔸).M (closedPool (shared take)) w, o = expected take w := by
    intro o ho
    obtain ⟨ℓ, _, hw, _, hr, rfl⟩ :=
      forced_fresh ht (St.enabledT_newlock _ _) (only_main hs) (turn_newlock ht) ho
    let τ := ((closedPool (shared take)).setTree Thr.main (start take ℓ)).setLock ℓ .free
    have he := after_newlock take (σ := τ) hs (set_cont ht ℓ) (by simp [τ, St.lk_setLock]) hr
    rw [he, restrict_expected take hw]
  obtain ⟨o, ho⟩ := pool_nonempty (σ := closedPool (shared take)) (w := w)
    (Machine.withGhost_equivariant equivariant) (Machine.withGhost_noInvent noInvent Heap.w1)
  change _ = {expected take w}
  exact Set.Subset.antisymm all (Set.singleton_subset_iff.mpr (all o ho ▸ ho))

end
end SSA.ThreadCounterexamples.Proofs
