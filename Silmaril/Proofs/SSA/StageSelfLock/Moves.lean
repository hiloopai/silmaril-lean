module

public import Silmaril.SSA.StageSelfLock.Defs
import Silmaril.Proofs.SSA.StageSelfLock.Laws

/-! Fitting products and the real return, resumption and release.

Independent proof work on Neel Krishnaswami’s SSA-v2.
See `docs/ssa/ssa-v2/comparisons/stage-self-lock.md` and `NOTICES/KrishnaswamiSSA`. -/

public section
noncomputable section

namespace SSA.StageSelfLock.Proofs
open Nom Pool SepAlg V76b54c82.SC.Pool
open scoped Pointwise ProdAlg
open Ve2a996fe.SC.Pool.LzSt (shown)

attribute [local instance] partSA

theorem bjE (f : Slot ℕ → P) (g : P) (hs : f .rest = emp) (hg : f .env = g) :
    BigJoin f {.rest, .env} g := by
  rw [← hg]
  exact BigJoin.insert (by simp) (BigJoin.singleton _ _) (hs ▸ join_comm (join_emp _))

theorem bj3 (f : Slot ℕ → P) (i : Slot ℕ) (hr : i ≠ .rest) (he : i ≠ .env)
    (hs : f .rest = emp) {z : P} (h : Join (f .env) (f i) z) :
    BigJoin f {.rest, .env, i} z :=
  BigJoin.insert (by simp [Ne.symm hr])
    (BigJoin.insert (by simp [Ne.symm he]) (BigJoin.singleton _ _) h) (hs ▸ join_comm (join_emp _))

theorem bj4 (f : Slot ℕ → P) (i : Slot ℕ) (hr : i ≠ .rest) (he : i ≠ .env) (hl : i ≠ .lock 0)
    (hs : f .rest = emp) {p z : P} (h : Join (f (.lock 0)) (f i) p) (hh' : Join (f .env) p z) :
    BigJoin f {.rest, .env, .lock 0, i} z :=
  BigJoin.insert (by simp [Ne.symm hr]) (BigJoin.insert (by simp [Ne.symm he])
    (BigJoin.insert (by simp [Ne.symm hl]) (BigJoin.singleton _ _) h) hh') (hs ▸ join_comm (join_emp _))

/-- Slot set for a table without join entries or tokens. -/
private abbrev simpleSlots (threads locks outputs : Finset ℕ) : Finset (Slot ℕ) :=
  insert .rest (insert .env (Finset.image Slot.thr threads ∪ Finset.image Slot.tok ∅ ∪
    Finset.image Slot.lock locks ∪ Finset.image Slot.ent ∅ ∪ Finset.image Slot.out outputs))

theorem prod0 : BigJoin (x0.pool.part (half false)) x0.pool.slots (half false) := by
  have h : x0.pool.slots = {.rest, .env} := by
    change simpleSlots ∅ ∅ ∅ = _
    simp [simpleSlots]
  rw [h]
  exact bjE _ _ rfl rfl

theorem prodOne (c : T Unit) (p g z : P) (h : Join g p z) :
    BigJoin ((Cfg.one Tbl.nil 1 c p none).part g) (Cfg.one Tbl.nil 1 c p none).slots z := by
  have hs : (Cfg.one Tbl.nil 1 c p none).slots = {.rest, .env, .thr 1} := by
    change simpleSlots {1} ∅ ∅ = _
    simp [simpleSlots]
  rw [hs]
  apply bj3 _ _ (by simp) (by simp) rfl
  exact h

theorem prod1 : BigJoin (live.part (half false)) live.slots (allC true) :=
  prodOne _ _ _ _ (join_comm hh)

theorem prod2R : BigJoin ((done Tbl.nil).part (half false)) (done Tbl.nil).slots after :=
  prodOne _ _ _ _ (join_comm qh)

theorem hhF : Join (half false) (half false) (allC false) := by
  apply join_cell
  exact ⟨rfl, rfl, by show (1 : ℚ) = 1 / 2 + 1 / 2; norm_num,
    fun h => Bool.noConfusion h.1, rfl⟩

theorem slotsFree : (done freed).slots = {.rest, .env, .lock 0, .thr 1} := by
  change simpleSlots {1} {0} ∅ = _
  simp [simpleSlots, Finset.pair_comm]

theorem prod2L : BigJoin ((done freed).part (half false)) (done freed).slots (allC false) := by
  rw [slotsFree]
  exact bj4 _ _ (by simp) (by simp) (by simp) rfl (qq false) hhF

theorem agreeH : held.Agree (allC true) := (fitsAt_held (ℓ := 0) (t := 1) (pr 0) releasing).agree

theorem goodH : held.Good sem := (fitsAt_held (ℓ := 0) (t := 1) (pr 0) releasing).good

theorem fit0 : FitsAt sem σ0 (half false) (allC true) := by
  refine ⟨?_, agreeH, goodH, Finset.disjoint_empty_right _⟩
  have hs : σ0.slots = {.rest, .env, .lock 0, .thr 1} := by
    change simpleSlots {1} {0} ∅ = _
    simp [simpleSlots, Finset.pair_comm]
  rw [hs]
  exact bj4 _ _ (by simp) (by simp) (by simp) rfl (join_comm (join_emp (half true))) (join_comm hh)

theorem fit1 : FitsAt sem σ1 (half false) (allC true) := by
  refine ⟨?_, agreeH, goodH, Finset.disjoint_empty_left _⟩
  have hs : σ1.slots = {.rest, .env, .lock 0, .out 1} := by
    change simpleSlots ∅ {0} {1} = _
    simp [simpleSlots]
  rw [hs]
  exact bj4 _ _ (by simp) (by simp) (by simp) rfl (join_comm (join_emp (half true))) (join_comm hh)

theorem slots2 : σ2.slots = {.rest, .env, .lock 0} := by
  change simpleSlots ∅ {0} ∅ = _
  simp [simpleSlots]

theorem fit2 : FitsAt sem σ2 (allC true) (allC true) := by
  refine ⟨?_, agreeH, goodH, Finset.disjoint_empty_left _⟩
  rw [slots2]
  exact bj3 _ _ (by simp) (by simp) rfl (join_emp (allC true))

theorem fit3 : FitsAt sem σ3 after (allC false) := by
  refine ⟨?_, ⟨fun _ => rfl, ?_, by intros; contradiction, by intros; contradiction⟩,
    ⟨?_, by intros; contradiction, fun _ _ _ => pr _⟩, Finset.disjoint_empty_left _⟩
  · have hs : σ3.slots = {.rest, .env, .lock 0} := by
      change simpleSlots ∅ {0} ∅ = _
      simp [simpleSlots]
    rw [hs]
    exact bj3 _ _ (by simp) (by simp) rfl (qa false)
  · intro ℓ
    change (FMap.single 0 _).val ℓ = ((FMap.single 0 _).val ℓ).map _
    by_cases h : ℓ = 0
    · subst ℓ; rfl
    · rw [FMap.val_single_of_ne h, FMap.val_single_of_ne h]; rfl
  · intro ℓ φ r h
    change (FMap.single 0 (0, LockE.free (qr false))).val ℓ = some (φ, .free r) at h
    by_cases hn : ℓ = 0
    · subst ℓ; rw [FMap.val_single_self] at h; cases h; rfl
    · rw [FMap.val_single_of_ne hn] at h; cases h

theorem singleGone {β : Type} (v : β) : (FMap.single 1 v).erase 1 = FMap.empty := by
  apply FMap.ext_val
  funext k
  by_cases h : k = 1 <;> simp [h]

theorem nilGone {β : Type} : (FMap.empty : FMap ℕ β).erase 1 = FMap.empty := by
  apply FMap.ext_val
  funext k
  by_cases h : k = 1 <;> simp [h]

theorem localsRet : Step M sem σ0 (half false) 1 ∅ ∅ σ1 := by
  have hf : ((σ0.dropThr 1).putOut 1 nextZ (half true)) = σ1 := by
    unfold Cfg.putOut Cfg.dropThr σ0 σ1 Cfg.one Cfg.oneRet
    simp only [singleGone]
    rfl
  rw [← hf]
  exact Step.ret (FMap.val_single_self _ _)

theorem rmRet : (sys M sem R).step (real σ0 q0) (real σ1 q0) := by
  have h : (sys M sem R).step (real σ0 q0) (D ∪ ∅ ∪ supp (𝔸 := ℕ) (allC true).1, σ1, q0) :=
    .mk fit0 localsRet (Finset.disjoint_empty_left _)
  rwa [seenFull] at h

theorem lmRet : (sys M sem L).step (lazyS σ0 x0) (lazyS σ1 x0) := by
  have h : (sys M sem L).step (lazyS σ0 x0)
      (D ∪ ∅ ∪ supp (𝔸 := ℕ) (allC true).1, σ1, Sum.inl x0) :=
    .mk (by change FitsAt sem σ0 (shown x0) _; rw [shown0]; exact fit0)
      (by change Step M sem σ0 (shown x0) _ _ _ σ1; rw [shown0]; exact localsRet)
      (Finset.disjoint_empty_left _)
  rwa [seenFull] at h

theorem mvCont : Move sem σ1 (half false) cont σ2 (allC true) := by
  have hf : (σ1.dropOut 1).dropTok 1 = σ2 := by
    unfold Cfg.dropTok Cfg.dropOut σ1 σ2 Cfg.oneRet tokOne
    simp only [singleGone, nilGone]
  rw [← hf]
  exact Move.cont (FMap.val_single_self _ _) (join_emp _) (join_comm hh)

theorem addLive : (((noneC Tbl.nil).setThr 1 releasing (half true)).putTok 1 none) = live := by
  unfold Cfg.putTok Cfg.setThr live Cfg.one tokOne noneC
  simp only [nilGone]
  rfl

theorem rmCont : R.move q0 ∅ ∅ cont false q1 := by
  have h : RsThr M sem Lib (Tree.go body) q0 ∅ ∅ cont q1 := by
    unfold q1
    rw [← addLive, ← go_next]
    exact RsThr.resume (Finset.notMem_empty _) (Finset.notMem_empty _)
      (by rw [go_next, addLive]; exact prod1)
  exact Or.inl ⟨h, by simp⟩

theorem putFree : held.lkIns 0 (0, .free (qr false)) = freed := by
  unfold held heldTbl Tbl.lkIns freed
  rw [fmap_single_insert]

theorem localRel : TAct sem held (half true) (.release 0 (qr false)) freed (qr false) := by
  rw [← putFree]
  exact TAct.release 0 (quarter true 0) (qr false) rfl (qq true)
    (FMap.val_single_self _ _) rfl (join_emp _) (join_comm (join_emp _))

theorem globalRel : TAct sem held (allC true) (.release 0 (qr false)) freed after := by
  rw [← putFree]
  exact TAct.release 0 (quarter true 0) (qr false) rfl (qa true)
    (FMap.val_single_self _ _) rfl qh (join_comm qh)

theorem mvRel : Move sem σ2 (allC true) rel σ3 after :=
  Move.node (EAct.node trivial globalRel) (Finset.disjoint_empty_left _)

theorem finish (tb : Tb) : ((live.withTbl tb).setThr 1 (Tree.ret ()) (qr false)) = done tb := by
  unfold Cfg.setThr Cfg.withTbl live done Cfg.one
  simp only [fmap_single_insert]

theorem bRel : BStep M sem live 1 ∅ ∅ (.node (.release 0 (qr false))) (done Tbl.nil) := by
  rw [← finish]
  exact BStep.node (FMap.val_single_self _ _) NodeOf.release localRel

theorem rmRel : R.move q1 ∅ ∅ rel false q2 :=
  Or.inl ⟨RsThr.thr (.node _) (.mk bRel prod2R), by simp⟩

theorem lRel : Step M sem (live.withTbl held) (half false) 1 ∅ ∅ (done freed) := by
  rw [← finish]
  exact Step.release (FMap.val_single_self _ _) localRel

end SSA.StageSelfLock.Proofs
