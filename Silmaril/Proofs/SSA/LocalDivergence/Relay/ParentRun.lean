module

public import Silmaril.SSA.LocalDivergence.Relay.ParentRun.Defs
public import Silmaril.SSA.LocalDivergence.Relay.WorkerRun.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Program.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Turns.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Owned.Thms

/-!
# Scheduling a source parent in Neel Krishnaswami's pool calculus

See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay.Proofs
open Pool SepAlg
open scoped ProdAlg

variable {D : Finset ℤ} {σ : Config Unit} {a : Tag} {x : ℤ} {m : Msg}

/-- Cancel the credential and the half sent to the child. -/
private theorem retained_share {i : ℕ} {y : ℤ} {c : Credit} {p q pc pp : PartR}
    (hp : Sub (handling wire i false) p) (hq : Join p (sealPart y c 0) q)
    (hc : pc ∈ sem (.send wire y c (i + 1))) (hj : Join pc pp q) :
    Sub (handling wire (i + 1) false) pp := by
  obtain ⟨_, h⟩ := hp
  obtain ⟨_, h₁, h₂⟩ := join_assoc (join_handling wire i) (join_comm h)
  obtain ⟨_, h₃, h₄⟩ := join_assoc (join_comm hc) hj
  rw [join_cancel (join_comm h₄) hq] at h₃
  rw [join_cancel (join_comm h₃) (join_comm h₂)]
  exact Sub.of_join_left h₁

theorem fork_turn (hs : Stable D σ) (hm : OnWire σ m) (hp : ParentAt σ a.1 (loopS a x)) :
    ∃ D' σ' t w, Path D σ D' σ' ∧ Stable D' σ' ∧ Keeps seed σ σ' ∧ OnWire σ' m ∧
      ParentAt σ' (a.1 + 1) (parent loopS (.take (updated a w.id) w.key)) ∧
      ActorAt σ' t w (.start (decide (a.1 = 0))) ∧ w.credit = .inr x ∧ t ∉ σ.pool.dom := by
  obtain ⟨p, ht, hshare⟩ := hp
  rw [loopS_eq, parent_pick] at ht
  obtain ⟨k, hk⟩ := D.exists_notMem
  obtain ⟨N, _, hkey⟩ := step_chooseKey hs.good hs.known.pool (by simp [NomSepAlg.supp_emp]) ht hk 0
  let σ₁ := σ.setThr seed (parent loopS (.mint a k (.inr x))) p
  change Step engine sem σ emp seed {k} N σ₁ at hkey
  obtain ⟨path₁, hs₁, keep₁⟩ := hs.step hkey (Finset.disjoint_singleton_left.mpr hk)
  have ht₁ : σ₁.pool.val seed = some (parent loopS (.mint a k (.inr x)), p) :=
    FMap.val_insert_self _ _ _
  rw [parent_mint] at ht₁
  obtain ⟨y, hy⟩ := (D ∪ N).exists_notMem
  let w : Worker := ⟨y, k, .inr x⟩
  obtain ⟨r, q, hl, hmint⟩ := step_newLock hs₁.good hs₁.known.pool ht₁ hy
  let σ₂ := (σ₁.withTbl (σ₁.toTbl.lkIns y (.credential w.credit, .free r))).setThr
    seed (parent loopS (.fork a w)) q
  change Step engine sem σ₁ emp seed {y} {y} σ₂ at hmint
  obtain ⟨path₂, hs₂, keep₂⟩ := hs₁.step hmint (Finset.disjoint_singleton_left.mpr hy)
  obtain ⟨_, _, hnone, hr, hj, hq, _⟩ := hl.newlock_inv
  have hwire : wire ≠ y := by
    intro h
    subst y
    exact Option.some_ne_none _ (hm.symm.trans hnone)
  have hseal : Join p (sealPart w.id w.credit 0) q := by
    change r = emp at hr
    rw [hr] at hj
    rw [join_func (join_comm hj) (join_emp _), sealPart, fraction_zero]
    exact hq
  have ht₂ : σ₂.pool.val seed = some (parent loopS (.fork a w), q) :=
    FMap.val_insert_self _ _ _
  rw [parent_fork] at ht₂
  obtain ⟨t, hfresh⟩ := (D ∪ N ∪ {y} ∪ σ.pool.dom).exists_notMem
  obtain ⟨hf, hnew⟩ := Finset.notMem_union.mp hfresh
  have hne : t ≠ seed := fun h => hnew (h.symm ▸ FMap.mem_dom_of_eq_some ht)
  obtain ⟨pc, pp, p', hc, hjc, hhandle, hfork⟩ :=
    step_spawn hs₂.good hs₂.known.pool (by simp [NomSepAlg.supp_emp]) ht₂ hf
  obtain ⟨path₃, hs₃, keep₃⟩ := hs₂.step hfork (Finset.disjoint_singleton_left.mpr hf)
  refine ⟨_, _, t, w, path₁.trans (path₂.trans path₃), hs₃, keep₁.trans (keep₂.trans keep₃),
    ?_, ?_, ?_, rfl, hnew⟩
  · exact (FMap.val_insert_of_ne _ hwire _).trans hm
  · exact ⟨p', FMap.val_insert_self _ _ _,
      (retained_share hshare hseal hc hjc).trans (Sub.of_join_left hhandle.fork_inv.2.1)⟩
  · exact ⟨pc, _, (FMap.val_insert_of_ne _ hne _).trans (FMap.val_insert_self _ _ _),
      Owned.of_send hc⟩

theorem finish_turn (hs : Stable D σ) (hm : OnWire σ m)
    (hp : ParentAt σ (a.1 + 1) (parent loopS (.take a x))) (ha : accepts a m = true) :
    ∃ D' σ', Path D σ D' σ' ∧ Stable D' σ' ∧ Keeps seed σ σ' ∧ OnWire σ' m ∧
      ParentAt σ' (a.1 + 1) (loopS (advance a) x) := by
  obtain ⟨p, ht, e, he⟩ := hp
  rw [parent_take] at ht
  obtain ⟨q, hacq, htake⟩ := step_acquire hs.good ht hm
  let T := σ.toTbl.lkIns wire (.channel, .held)
  let σ₁ := (σ.withTbl T).setThr seed (parent loopS (.look a x)) q
  change Step engine sem σ emp seed ∅ _ σ₁ at htake
  obtain ⟨path₁, hs₁, keep₁⟩ := hs.step htake (Finset.disjoint_empty_left _)
  obtain ⟨_, _, _, hheld, hmsg⟩ := acquire_split hacq he
  have ht₁ : σ₁.pool.val seed = some (parent loopS (.look a x), q) :=
    FMap.val_insert_self _ _ _
  rw [parent_look] at ht₁
  have hread := step_read hs₁.good ht₁ (payload_sub (Sub.of_join_right hmsg))
  simp only [ha, ↓reduceIte] at hread
  let σ₂ := σ₁.setThr seed (parent loopS (.give a x)) q
  change Step engine sem σ₁ emp seed ∅ _ σ₂ at hread
  obtain ⟨path₂, hs₂, keep₂⟩ := hs₁.step hread (Finset.disjoint_empty_left _)
  -- Reading leaves the whole payload untouched, so release reverses the acquisition.
  obtain ⟨_, hrest, hj⟩ := join_assoc (join_comm hheld) hmsg
  have hrel : TAct sem T q (.release wire (payload m)) (T.lkIns wire (.channel, .free (payload m))) p :=
    .release wire (fraction (a.1 + 1) true .channel) (payload m) rfl (join_comm hj)
      (FMap.val_insert_self _ _ _) ⟨m, rfl⟩ (join_comm hrest) he
  have ht₂ : σ₂.pool.val seed = some (release (loopS (advance a) x), q) :=
    FMap.val_insert_self _ _ _
  have hgive := Step.release (M := engine) (g := emp) ht₂ hrel
  obtain ⟨path₃, hs₃, keep₃⟩ := hs₂.step hgive (Finset.disjoint_empty_left _)
  exact ⟨_, _, path₁.trans (path₂.trans path₃), hs₃, keep₁.trans (keep₂.trans keep₃),
    FMap.val_insert_self _ _ _, p, FMap.val_insert_self _ _ _, e, he⟩

end SSA.LocalDivergence.Relay.Proofs
