module

public import Silmaril.Proofs.SSA.AcquireChoice.Descent

/-!
# Two fitting worlds force a contradiction for every upper tree

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §10.2 X5(c)–(d),
revision `aa55df56b101537cecd84b3411535fad12ca07fb`. Independent Silmaril proof.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/acquire-choice.md`.
-/

@[expose] public section

namespace SSA.Pool.AcquireChoice.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

section Worlds

variable {i k t : ℕ}

theorem left (k i : ℕ) (b : Bool) : (table k i b).lk.val k = some (gate i, .free (parcel i b)) :=
  FMap.val_insert_self ..

theorem right (ne : k ≠ i) (b : Bool) : (table k i b).lk.val i = some (entry b) :=
  (FMap.val_insert_of_ne _ ne.symm _).trans (FMap.val_single_self ..)

theorem away {l : ℕ} (nk : l ≠ k) (ni : l ≠ i) (b : Bool) : (table k i b).lk.val l = none :=
  (FMap.val_insert_of_ne _ nk _).trans (FMap.val_single_of_ne ni _)

theorem table_good (ne : k ≠ i) (b : Bool) : (table k i b).Good sem := by
  refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ => precise _⟩
  intro l R r h
  by_cases ek : l = k
  · subst l; rw [left] at h; cases h; exact ⟨b, rfl⟩
  by_cases ei : l = i
  · subst l; rw [right ne] at h; cases b <;> cases h; rfl
  rw [away ek ei] at h; cases h

theorem frame_join (ne : k ≠ i) (b : Bool) :
    Join (frame k i b) (cell2 World k (outer i false) i (inner b)) (whole k i b) := by
  cases b
  · exact join_cell2 (cjoin_half_free _) (cjoin_half _)
  have j := join_cell (W := World) (ℓ := k) (cjoin_half_free (gate i))
  have a := join_comm (join_cell_cell2 (W := World) ne (LCell.full false (gate i)) (inner true))
  obtain ⟨_, h, all⟩ := join_assoc j a
  obtain rfl := join_func h (join_comm (join_cell_cell2 ne _ _))
  exact all

theorem fits (ne : k ≠ i) (b : Bool) (c : Code) :
    FitsAt sem (pool k i t b c) (frame k i b) (whole k i b) := by
  let σ := pool k i t b c
  let g := frame k i b
  have hs : σ.slots = insert Slot.rest (insert Slot.env (insert (Slot.lock k)
      (insert (Slot.lock i) {Slot.thr t}))) := by
    change insert Slot.rest (insert Slot.env (σ.pool.dom.image Slot.thr ∪ σ.tok.dom.image Slot.tok ∪
      σ.lk.dom.image Slot.lock ∪ σ.th.dom.image Slot.ent ∪ σ.out.dom.image Slot.out)) = _
    have ht : σ.tok = FMap.empty := rfl
    rw [ht]
    ext a
    simp [σ, Cfg.one, table]
    tauto
  have ht : σ.pool.val t = some (c, start k i) := FMap.val_single_self ..
  have hk : σ.lk.val k = some (gate i, .free (parcel i b)) := left ..
  have hi' : σ.lk.val i = some (entry b) := right ne b
  refine ⟨?_, ⟨fun _ => rfl, ?_, fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩,
    table_good ne b, ?_⟩
  · change BigJoin (σ.part g) σ.slots _
    rw [hs]
    have h₁ := BigJoin.singleton (σ.part g) (Slot.thr t)
    rw [Cfg.part_thr_of ht] at h₁
    have hiEmp : σ.part g (.lock i) = emp := by rw [Cfg.part_lock_of hi']; cases b <;> rfl
    have h₂ := BigJoin.insert (i := Slot.lock i) (by simp) h₁
      (by rw [hiEmp]; exact join_comm (join_emp _))
    have h₃ := BigJoin.insert (i := Slot.lock k) (by simp [ne]) h₂
      (by rw [Cfg.part_lock_of hk]; exact join_cell_cell2 ne (outer i false) (inner b))
    have h₄ := BigJoin.insert (i := Slot.env) (by simp) h₃ (frame_join ne b)
    exact BigJoin.insert (i := Slot.rest) (by simp) h₄ (join_comm (join_emp _))
  · intro l
    change ((FMap.single i (LCell.full (entry b).2.isHeld (entry b).1)).insert k
      (LCell.full false (gate i))).val l = ((table k i b).lk.val l).map _
    by_cases ek : l = k
    · subst l; rw [FMap.val_insert_self, left]; rfl
    by_cases ei : l = i
    · subst l; rw [FMap.val_insert_of_ne _ ek, FMap.val_single_self, right ne]; rfl
    rw [FMap.val_insert_of_ne _ ek, FMap.val_single_of_ne ei, away ek ei]; rfl
  · simp [pool, Cfg.one]

theorem paired_tables (ne : k ≠ i) (c : Code) : Sync i (pool k i t false c) (pool k i t true c) := by
  refine ⟨fun _ => rfl, ?_, fun _ => rfl, right ne false, right ne true⟩
  intro l ni
  change ((table k i false).lk.val l).map lockTag = ((table k i true).lk.val l).map lockTag
  by_cases nk : l = k
  · subst l; rw [left, left]; rfl
  rw [away nk ni, away nk ni]

theorem starts (k i t : ℕ) (b : Bool) (D : Finset ℕ) :
    ∃ U, D ⊆ U ∧ Start (Observer (frame k i b)) U (table k i b) t (start k i) none .unit := by
  let A := (gate i, parcel i b)
  let U := {k, i, t} ∪ D ∪ supp (start k i) ∪ supp (frame k i b) ∪ supp (entry b).1 ∪ supp A
  have cov : {k, i, t} ⊆ U ∧ D ⊆ U ∧ supp (start k i) ⊆ U ∧ supp (frame k i b) ⊆ U ∧
      supp (entry b).1 ⊆ U ∧ supp A ⊆ U := by
    have h : {k, i, t} ∪ D ∪ supp (start k i) ∪ supp (frame k i b) ∪ supp (entry b).1 ∪ supp A ⊆ U :=
      subset_rfl
    simpa only [Finset.union_subset_iff, and_assoc] using h
  obtain ⟨all, sub, hp, hg, hi', hk⟩ := cov
  refine ⟨U, sub, Env.still_named hg, all (by simp), ?_, hp, fun _ h => (nomatch h), fun _ _ => rfl⟩
  have hs : Supports (↑U : Set ℕ) (entry b) := by
    refine supports_pair (supports_iff_supp.mpr hi') ?_
    cases b
    · exact fun _ _ => rfl
    · exact fun π _ => congrArg LockE.free (NomSepAlg.smul_emp π)
  have ht : Supports (↑U : Set ℕ) (gate i, LockE.free (parcel i b)) := by
    intro π hπ
    exact congrArg (fun p : Formula × Resource => (p.1, LockE.free p.2)) (supports_iff_supp.mpr hk π hπ)
  exact Tbl.supports_iff.mpr ⟨FMap.supports_insert (FMap.supports_single (all (by simp))
    hs) (all (by simp)) ht, FMap.supports_empty⟩

/-- Both starts can use the same finite reservation, however many names the upper tree uses. -/
theorem both_starts (k i t : ℕ) (D : Finset ℕ) :
    ∃ U, D ⊆ U ∧ ∀ b, Start (Observer (frame k i b)) U (table k i b) t (start k i) none .unit := by
  obtain ⟨K, dK, loSt⟩ := starts k i t false D
  obtain ⟨U, kU, hiSt⟩ := starts k i t true K
  exact ⟨U, dK.trans kU, fun b => by cases b <;> first | exact loSt.mono kU | exact hiSt⟩

theorem held_ne (ne : k ≠ i) : held k i false ≠ held k i true := by
  intro e
  have atInner (b : Bool) : (held k i b).2.2.1.val i = some (inner b) :=
    (FMap.val_insert_of_ne _ ne.symm _).trans (FMap.val_single_self ..)
  have h := atInner false
  rw [e, atInner true] at h
  cases congrArg LCell.fml (Option.some.inj h)

end Worlds

section Result

variable {i k t : ℕ} {D : Finset ℕ}

theorem delivery (ne : k ≠ i) (b : Bool) :
    Step machine sem (pool k i t b (subject k i)) (frame k i b) t ∅ {i}
      (Cfg.one ((table k i b).lkIns k (gate i, .held)) t (rest k i) (held k i b) none) := by
  let σ := pool k i t b (subject k i)
  let T := (table k i b).lkIns k (gate i, .held)
  let τ : Config := Cfg.one T t (rest k i) (held k i b) none
  have act : TAct sem σ.toTbl (start k i) (.acquire k (parcel i b)) T (held k i b) :=
    TAct.acquire k (outer i false) _ rfl (join_comm (join_emp _)) (left ..)
      (join_comm (join_emp _)) (join_comm (join_cell_cell2 ne _ _))
  have ht : σ.pool.val t = some (subject k i, start k i) := FMap.val_single_self ..
  have e : (σ.withTbl T).setThr t (rest k i) (held k i b) = τ := one_setThr ..
  change Step machine sem σ _ t ∅ {i} τ
  rw [← e, ← supp_parcel i b]
  exact Step.acquire ht act

theorem subject_stuck (ne : k ≠ i) :
    StuckAt machine sem (Observer (frame k i false)) D (pool k i t false (subject k i)) .unit .unit := by
  let σ := pool k i t false (subject k i)
  let T := (table k i false).lkIns k (gate i, .held)
  let τ : Config := Cfg.one T t (rest k i) (held k i false) none
  let g := frame k i false
  have step' : Step machine sem σ g t ∅ (supp (parcel i false)) τ := by
    rw [supp_parcel]
    exact delivery ne false
  have hole : T.lk.val i = some (lo, .held) := (FMap.val_insert_of_ne _ ne.symm _).trans (right ne false)
  let U := D ∪ supp (parcel i false) ∪ supp (whole k i false).1
  have done : StuckAt machine sem (Observer g) U τ .unit .unit :=
    stuckAt_acquire_held hole (fun _ _ _ _ _ h => h)
  obtain ⟨V, σ', hr, live, dead⟩ := done
  obtain ⟨_, r⟩ := reach_still_iff.mp hr
  have one : GStep machine sem g D σ ∅ U τ := .mk (fits ne false _) step' (by simp)
  exact ⟨V, σ', reach_still_iff.mpr ⟨_, .step one r⟩, live, dead⟩

theorem no_upper (ne : k ≠ i) {w : Code} {m : WithTop ℕ}
    (le : LeRet machine sem D (subject k i) w (start k i)) :
    ¬ safe True k i D w (start k i) m ∅ := by
  intro total
  let root := max k i + 1
  obtain ⟨U, sub, st⟩ := both_starts k i root D
  have showStuck := le.stuck (Observer (frame k i false)) U .unit root (table k i false)
    none sub (st false) (stopOk_empty none) ⟨_, fits ne false _⟩ .unit (subject_stuck ne)
  have can (b : Bool) : Ready U (pool k i root b w) :=
    Ready.one sub total (fun _ => rfl) (table_good ne b)
  have pa : Paired (frame k i false) k i U (pool k i root false w) :=
    ⟨pool k i root true w, _, _, fits ne false _, fits ne true _, rfl, paired_tables ne w,
      can false, can true, (st true).known (total.supports.mono sub)⟩
  exact pa.not_stuck showStuck

theorem not_below (ne : k ≠ i) (D : Finset ℕ) (m : WithTop ℕ) :
    ¬ below k i D (subject k i) (start k i) m ∅ := by
  rintro ⟨_, _, _, le, hs⟩
  exact no_upper ne le hs

theorem acquire_counterexample (ne : k ≠ i) (hk : k ∈ D) (hi' : i ∈ D) :
    machine.SafeDTFRev True sem lvl (fun Q _ => SC.Pool.TotBelow machine sem lvl Q)
      (post k i) (fun _ _ => ∅) D (subject k i) (start k i) 2 ∅ ∧
    ¬ below k i D (subject k i) (start k i) 2 ∅ :=
  ⟨premise ne hk hi', not_below ne D 2⟩

end Result

end
end SSA.Pool.AcquireChoice.Proofs
