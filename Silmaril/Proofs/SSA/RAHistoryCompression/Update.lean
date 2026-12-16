module

public import Silmaril.Proofs.SSA.RAHistoryCompression.Log

public section

namespace SSA.RAF.Proofs

open Nom
variable {A : Type} [DecidableEq A] [Infinite A]
  {D E : Finset A} {J K : Archive A} {m n : RAV.Mem A} {U V : RA.View A}
  {x : A} {v : Val A} {t a : ℕ}

theorem initial : Related (∅ : Finset A) (fun _ => .empty) FMap.empty :=
  ⟨fun _ _ h => (h rfl).elim, fun _ => .vacant rfl rfl, fun _ _ => rfl, by rw [FMap.supp_empty]⟩

theorem view_names (h : Related D J m) (k : Views J U V) : supp (𝔸 := A) V ⊆ D := by
  intro x hx
  by_contra hn
  have he := h.unused x hn
  have hb := view_bound k.justified (h.bound x)
  have hd : ¬(J x).dead := by simp [he, Log.empty, Log.dead, Log.tip, RA.Hist.empty]
  rw [k.clock x hd, he, stamp, ite_eq_right (RA.View.mem_supp.mp hx)] at hb
  exact Nat.not_succ_le_zero _ hb

theorem live_of_cell (h : Related D J m) (he : m.val x ≠ none) : (J x).live := by
  cases h.cell x with
  | vacant _ hc | retired _ hc => exact (he hc).elim
  | current _ _ hv _ _ => exact ⟨_, _, hv⟩

theorem current (h : Related D J m) (hl : (J x).live) :
    ∃ t, ∃ ht : 0 < t, ∃ v W Z, (J x).na = t + 1 ∧ (J x).tip = some (.data v, W) ∧
      Views J W Z ∧ m.val x = some ⟨.one t ht (v, Z)⟩ := by
  cases h.cell x with
  | vacant he _ => exact ((tip_ne hl) (by rw [he]; rfl)).elim
  | retired hd _ => exact (not_dead hl hd).elim
  | current ht hn he hv hm => exact ⟨_, ht, _, _, _, hn, he, hv, hm⟩

/-- Only the updated location needs a new witness. The other message
publications remain justified because the archive grows. -/
theorem replace_cell (h : Related D J m) (g : Extends J K) (de : D ⊆ E) (hx : x ∈ E)
    (other : ∀ y, y ≠ x → K y = J y ∧ n.val y = m.val y)
    (hb : (K x).bounded) (hc : CellMatch K (K x) (n.val x)) (hn : supp (𝔸 := A) n ⊆ E) :
    Related E K n := by
  refine ⟨?_, ?_, ?_, hn⟩
  · intro y
    by_cases he : y = x
    · exact he ▸ hb
    · rw [(other y he).1]; exact h.bound y
  · intro y
    by_cases he : y = x
    · exact he ▸ hc
    · rw [(other y he).1, (other y he).2]; exact cell_mono g (h.cell y)
  · intro y hy
    rw [(other y (by rintro rfl; exact hy hx)).1]
    exact h.unused y fun h' => hy (de h')

theorem replace_data (h : Related D J m) (k : Views J U V) (ht : 0 < t)
    (g : Extends J K) (other : ∀ y, y ≠ x → K y = J y)
    (hb : (K x).bounded) (hn : (K x).na = t + 1) (hu : U.ts x ≤ t + 1)
    (he : (K x).tip = some (.data v, U.set x (t + 1))) :
    Related (insert x (D ∪ supp v)) K (RAV.wr m x t ht v V) ∧
      Views K (U.set x (t + 1)) (V.set x t) := by
  have old := views_mono g k
  have hv : Views K (U.set x (t + 1)) (V.set x t) := by
    refine ⟨justified_set old.justified hu (p := .data v) (by simpa [Log.tip, hn] using he), ?_⟩
    intro y hy
    by_cases e : y = x
    · subst y; simp [stamp, Nat.ne_of_gt ht]
    · rw [RA.View.set_ts_ne _ _ e, RA.View.set_ts_ne _ _ e, old.clock y hy]
  refine ⟨replace_cell (x := x) h g ?_ (Finset.mem_insert_self ..)
    (fun y e => ⟨other y e, RAV.wr_val_of_ne _ e ..⟩) hb
    (.current ht hn he hv (RAV.wr_val_self ..)) ?_, hv⟩
  · exact fun _ hy => Finset.mem_insert_of_mem (Finset.mem_union_left _ hy)
  · intro y hy
    have hs := RAV.supp_wr_subset m x t ht v V hy
    simp only [Finset.mem_insert, Finset.mem_union] at hs ⊢
    rcases hs with he | hm | hp | hw
    · exact .inl he
    · exact .inr (.inl (h.names hm))
    · exact .inr (.inr hp)
    · exact .inr (.inl (view_names h k hw))

theorem write_related (h : Related D J m) (k : Views J U V) (hl : (J x).live)
    (ht : 0 < t) (hw : (J x).writes (U.ts x) (t + 1)) :
    Related (insert x (D ∪ supp v)) (push J U x (t + 1) (.data v)) (RAV.wr m x t ht v V) ∧
      Views (push J U x (t + 1) (.data v)) (U.set x (t + 1)) (V.set x t) := by
  exact replace_data h k ht (push_grows hw (not_dead hl)) (fun _ e => push_other _ _ e ..)
    (push_bound hw) (by simp)
    ((view_bound k.justified (h.bound x)).trans (hw.2.2 _ (tip_ne hl)).le) (by simp [Log.tip])

theorem alloc_related (h : Related D J m) (k : Views J U V) (hx : J x = .empty)
    (ht : 0 < t) (ha : 0 < a) (hat : a < t + 1) :
    Related (insert x (D ∪ supp v)) (initAt J U x a (t + 1) v) (RAV.wr m x t ht v V) ∧
      Views (initAt J U x a (t + 1) v) ((U.set x a).set x (t + 1)) (V.set x t) := by
  rw [set_twice]
  obtain ⟨_, hw⟩ := (alloc_times (U := U) hx).mpr ⟨ha, hat⟩
  have hu := view_bound k.justified (h.bound x)
  rw [hx] at hu
  exact replace_data h k ht (init_grows hx ha hat)
    (fun _ e => by rw [initAt, push_other _ _ e, push_other _ _ e])
    (push_bound hw) (by simp [initAt]) (hu.trans (Nat.zero_le _)) (by simp [initAt, Log.tip])

theorem free_related (h : Related D J m) (k : Views J U V) (hl : (J x).live)
    (hw : (J x).writes (U.ts x) t) :
    Related D (push J U x t .deleted) (m.erase x) ∧
      Views (push J U x t .deleted) (U.set x t) V := by
  have hx : x ∈ D := by
    by_contra hn
    exact tip_ne hl (by rw [h.unused x hn]; rfl)
  have g : Extends J (push J U x t .deleted) := push_grows hw (not_dead hl)
  have hd : (push J U x t .deleted x).dead := ⟨U.set x t, by simp [Log.tip]⟩
  refine ⟨replace_cell h g (by rfl) hx
    (fun _ e => ⟨push_other _ _ e .., FMap.val_erase_of_ne _ e⟩)
    (push_bound hw) (.retired hd (FMap.val_erase_self ..))
    ((FMap.supp_erase_subset _ _).trans h.names), ?_⟩
  have old := views_mono g k
  have hu := (view_bound k.justified (h.bound x)).trans (hw.2.2 _ (tip_ne hl)).le
  refine ⟨justified_set old.justified hu (p := .deleted) (by simp), ?_⟩
  intro y hy
  have e : y ≠ x := by rintro rfl; exact hy hd
  exact (RA.View.set_ts_ne U t e).trans (old.clock y hy)

end SSA.RAF.Proofs
