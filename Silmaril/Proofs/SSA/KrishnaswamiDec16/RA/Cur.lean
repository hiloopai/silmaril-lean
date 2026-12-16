module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Cur.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Cur.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Cur.proof_smul {V : RA.View 𝔸} {p : Mem 𝔸} (h : Cur V p) (π : FinPerm 𝔸) :
    Cur (π • V) (π • p) := fun l c e => by
  rw [FMap.smul_val] at e
  cases e' : p.val (π⁻¹ l) with
  | none => rw [e'] at e; cases e
  | some c' =>
    rw [e'] at e
    obtain rfl : π • c'.val = c := Excl.mk.inj (Option.some.inj e)
    obtain ⟨h1, h2⟩ := h (π⁻¹ l) c'.val e'
    rw [Hist.lastVw_smul, Hist.lastTs_smul, RA.View.smul_ts]
    exact ⟨RA.View.smul_le h1, h2⟩

omit [Infinite 𝔸] in
theorem Cur.proof_remove {V : RA.View 𝔸} {p : Mem 𝔸} (h : Cur V p) (l : 𝔸) :
    Cur V (FMap.erase p l) := fun a c e => by
  by_cases ha : a = l
  · subst ha
    rw [FMap.val_erase_self] at e
    cases e
  · rw [FMap.val_erase_of_ne _ ha] at e
    exact h a c e

omit [Infinite 𝔸] in
theorem Cur.proof_wr {V : RA.View 𝔸} {p : Mem 𝔸} (h : Cur V p) {l : 𝔸} {t : ℕ} (hV : V.ts l ≤ t)
    (ht : 0 < t) (v : Val 𝔸) : Cur (V.set l t) (wr p l t ht v V) := fun a c e => by
  by_cases ha : a = l
  · subst ha
    rw [wr_val_self] at e
    obtain rfl := Excl.mk.inj (Option.some.inj e)
    rw [Hist.lastVw_one, Hist.lastTs_one, RA.View.set_ts_self]
    exact ⟨le_rfl, le_rfl⟩
  · rw [wr_val_of_ne _ ha] at e
    exact (h.mono (RA.View.le_set hV)) a c e

omit [Infinite 𝔸] in
theorem proof_vofHeap_ts (h : Heap 𝔸) (a : 𝔸) : (vofHeap h).ts a = if a ∈ h.dom then 1 else 0 := rfl

theorem proof_supp_vofHeap_subset (h : Heap 𝔸) : supp (𝔸 := 𝔸) (vofHeap h) ⊆ supp h := fun a ha => by
  rw [RA.View.mem_supp, proof_vofHeap_ts] at ha
  by_cases hd : a ∈ h.dom
  · exact Heap.dom_subset_supp h hd
  · exact (ha (RA.ifn hd)).elim

omit [Infinite 𝔸] in
theorem proof_cur_ofHeap (h : Heap 𝔸) : Cur (vofHeap h) (ofHeap h) := fun l c e => by
  have hl : l ∈ h.dom := FMap.mem_dom_of_eq_some e
  rw [ofHeap_val] at e
  cases e' : h.val l with
  | none => rw [e'] at e; cases e
  | some v =>
    rw [e'] at e
    obtain rfl := Excl.mk.inj (Option.some.inj e)
    rw [Hist.lastVw_one, Hist.lastTs_one, proof_vofHeap_ts, RA.ifp hl]
    refine ⟨fun a => ?_, le_rfl⟩
    by_cases ha : a = l
    · rw [ha, RA.View.set_ts_self, proof_vofHeap_ts, RA.ifp hl]
    · rw [RA.View.set_ts_ne _ _ ha]
      exact Nat.zero_le _

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_exists_hist {m : Mem 𝔸} {l : 𝔸} (hl : l ∈ m.dom) : ∃ h, m.val l = some ⟨h⟩ := by
  obtain ⟨c, e⟩ := FMap.mem_dom_iff.1 hl
  exact ⟨c.val, e⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_exists_hist_of_erase {m : Mem 𝔸} {l : 𝔸} {v : Val 𝔸} (e : (erase m).val l = some v) :
    ∃ h, m.val l = some ⟨h⟩ ∧ h.lastVal = v := by
  obtain ⟨h, eh⟩ := proof_exists_hist (m := m) (Heap.mem_dom_of_eq_some e)
  rw [erase_val_some eh] at e
  exact ⟨h, eh, Option.some.inj e⟩

theorem proof_std_read {w : Heap 𝔸} {l : 𝔸} {v : Val 𝔸} (e : w.val l = some v) :
    (Std.machD16 𝔸).step ⟨SEOpD16.read, l⟩ w =
      some ({Res.mk ∅ (v, w)} : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))) := by
  rw [Std.step_readD16, e]
  rfl

theorem proof_std_write {w : Heap 𝔸} {l : 𝔸} (hl : l ∈ w.dom) (v : Val 𝔸) :
    (Std.machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ w =
      some ({Res.mk ∅ (PUnit.unit, w.set l v)} : Set (Res 𝔸 (PUnit × Heap 𝔸))) :=
  (Std.step_writeD16 l v w).trans (RA.ifp hl)

theorem proof_std_free {w : Heap 𝔸} {l : 𝔸} (hl : l ∈ w.dom) :
    (Std.machD16 𝔸).step ⟨SEOpD16.free, l⟩ w =
      some ({Res.mk ∅ (PUnit.unit, w.erase l)} : Set (Res 𝔸 (PUnit × Heap 𝔸))) :=
  (Std.step_freeD16 l w).trans (RA.ifp hl)

theorem proof_act_fault (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) (V : RA.View 𝔸) (m : Mem 𝔸) :
    (Std.machD16 𝔸).step ⟨k, a⟩ (erase m) = none → (mach 𝔸).step ⟨k, (a, V)⟩ m = none := by
  cases k with
  | read =>
    revert a
    intro (l : 𝔸) (h : (Std.machD16 𝔸).step ⟨SEOpD16.read, l⟩ (erase m) = none)
    cases e : m.val l with
    | none => exact step_read_none e
    | some c =>
      rw [proof_std_read (erase_val_some (h := c.val) e)] at h
      cases h
  | write =>
    obtain ⟨l, v⟩ : 𝔸 × Val 𝔸 := a
    intro (h : (Std.machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ (erase m) = none)
    by_cases hl : l ∈ m.dom
    · rw [proof_std_write (w := erase m) hl v] at h
      cases h
    · exact step_write_none (FMap.val_eq_none hl)
  | alloc =>
    revert a
    intro (v : Val 𝔸) (h : (Std.machD16 𝔸).step ⟨SEOpD16.alloc, v⟩ (erase m) = none)
    rw [Std.step_allocD16] at h
    cases h
  | free =>
    revert a
    intro (l : 𝔸) (h : (Std.machD16 𝔸).step ⟨SEOpD16.free, l⟩ (erase m) = none)
    by_cases hl : l ∈ m.dom
    · rw [proof_std_free (w := erase m) hl] at h
      cases h
    · exact step_free_none (FMap.val_eq_none hl)
  | flip =>
    revert a
    intro (u : PUnit) (h : (Std.machD16 𝔸).step ⟨SEOpD16.flip, u⟩ (erase m) = none)
    rw [Std.step_flip] at h
    cases h

theorem proof_act_erase (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) (V : RA.View 𝔸) (m : Mem 𝔸) :
    ∀ (B : Finset 𝔸) (b : (Std.asigD16 𝔸).Ret k) (V' : RA.View 𝔸) (m' : Mem 𝔸),
      (mach 𝔸).ActStep ⟨k, (a, V)⟩ m B (b, V') m' →
        (Std.machD16 𝔸).ActStep ⟨k, a⟩ (erase m) B b (erase m') ∧ V ≤ V' := by
  cases k with
  | read =>
    revert a
    rintro (l : 𝔸) B (b : Val 𝔸) V' m' ⟨O, hstep, hmem, hsub, -⟩
    change (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m = some O at hstep
    obtain ⟨h, e, -⟩ := read_ne_none (by rw [hstep]; exact Option.some_ne_none O)
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := read_mem e hstep hmem hsub
    exact ⟨⟨_, proof_std_read (erase_val_some e), Set.mem_singleton _, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩, RA.View.le_sup_left _ _⟩
  | write =>
    obtain ⟨l, v⟩ : 𝔸 × Val 𝔸 := a
    rintro B (b : PUnit) V' m' ⟨O, hstep, hmem, hsub, -⟩
    change (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m = some O at hstep
    obtain ⟨h, e, -⟩ := write_ne_none (by rw [hstep]; exact Option.some_ne_none O)
    obtain ⟨-, rfl, t, ht, h1, -, rfl, rfl⟩ := write_mem e hstep hmem hsub
    refine ⟨⟨_, proof_std_write (w := erase m) (FMap.mem_dom_of_eq_some e) v, ?_, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩, RA.View.le_set h1.le⟩
    rw [erase_wr]
    exact Set.mem_singleton _
  | alloc =>
    revert a
    rintro (v : Val 𝔸) B (b : 𝔸) V' m' ⟨O, hstep, hmem, hsub, -⟩
    change (mach 𝔸).step ⟨SEOpD16.alloc, (v, V)⟩ m = some O at hstep
    obtain ⟨rfl, hbm, hbv, hbV, t, ht, rfl, rfl⟩ := alloc_mem hstep hmem hsub
    have hbe : b ∉ supp (𝔸 := 𝔸) (erase m) := fun h => hbm (supp_erase_subset m h)
    refine ⟨⟨_, Std.step_allocD16 v (erase m), ⟨b, hbe, hbv, ?_⟩, ?_,
      Finset.disjoint_singleton_left.2 hbe⟩, RA.View.le_set ?_⟩
    · rw [erase_wr]
      rfl
    · show {b} ⊆ supp (𝔸 := 𝔸) ((b, erase (wr m b t ht v V)) : 𝔸 × Heap 𝔸)
      rw [supp_prod, supp_name]
      exact Finset.subset_union_left
    · rw [RA.View.ts_eq_zero hbV]
      exact Nat.zero_le _
  | free =>
    revert a
    rintro (l : 𝔸) B (b : PUnit) V' m' ⟨O, hstep, hmem, hsub, -⟩
    change (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m = some O at hstep
    obtain ⟨h, e, -⟩ := free_ne_none (by rw [hstep]; exact Option.some_ne_none O)
    obtain ⟨-, rfl, rfl, rfl⟩ := free_mem e hstep hmem hsub
    refine ⟨⟨_, proof_std_free (w := erase m) (FMap.mem_dom_of_eq_some e), ?_, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩, le_rfl⟩
    rw [erase_remove]
    exact Set.mem_singleton _
  | flip =>
    revert a
    rintro (u : PUnit) B (b : PUnit ⊕ PUnit) V' m' ⟨O, hstep, hmem, hsub, -⟩
    change (mach 𝔸).step ⟨SEOpD16.flip, (u, V)⟩ m = some O at hstep
    obtain ⟨rfl, rfl, rfl⟩ := flip_mem hstep hmem hsub
    refine ⟨⟨_, Std.step_flip u (erase m'), ?_, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩, le_rfl⟩
    rcases b with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem proof_act_lift (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) (V : RA.View 𝔸) (m : Mem 𝔸) :
    (mach 𝔸).step ⟨k, (a, V)⟩ m ≠ none →
      ∀ (B : Finset 𝔸) (b : (Std.asigD16 𝔸).Ret k) (h' : Heap 𝔸),
        (Std.machD16 𝔸).ActStep ⟨k, a⟩ (erase m) B b h' → Disjoint B (supp a) → Disjoint B (supp V) →
          Disjoint B (supp m) →
            ∃ V' m', (mach 𝔸).ActStep ⟨k, (a, V)⟩ m B (b, V') m' ∧ erase m' = h' := by
  cases k with
  | read =>
    revert a
    rintro (l : 𝔸) (h0 : (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m ≠ none) B (b : Val 𝔸) h'
      ⟨O, hstep, hmem, hsub, -⟩ - - -
    obtain ⟨h, e, hV⟩ := read_ne_none h0
    obtain ⟨rfl, rfl, rfl⟩ := Std.read_memD16 (erase_val_some e) hstep hmem hsub
    exact ⟨_, m, ⟨_, step_read e hV, Set.mem_singleton _, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩, rfl⟩
  | write =>
    obtain ⟨l, v⟩ : 𝔸 × Val 𝔸 := a
    rintro (h0 : (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m ≠ none) B (b : PUnit) h'
      ⟨O, hstep, hmem, hsub, -⟩ - - -
    obtain ⟨h, e, hV⟩ := write_ne_none h0
    obtain ⟨rfl, rfl⟩ := Std.write_memD16 (w := erase m) (FMap.mem_dom_of_eq_some e) hstep hmem hsub
    refine ⟨V.set l (max (V.ts l) h.lastTs + 1),
      wr m l (max (V.ts l) h.lastTs + 1) (Nat.succ_pos _) v V,
      ⟨_, step_write e hV, ⟨_, Nat.succ_pos _, Nat.lt_succ_of_le (le_max_left _ _),
        Nat.lt_succ_of_le (le_max_right _ _), rfl⟩, Finset.empty_subset _,
        Finset.disjoint_empty_left _⟩, erase_wr _ _ _ _ _ _⟩
  | alloc =>
    revert a
    rintro (v : Val 𝔸) - B (b : 𝔸) h' ⟨O, hstep, hmem, hsub, hdw⟩ (hdv : Disjoint B (supp v)) hdV hdm
    obtain ⟨rfl, -, hbv, rfl⟩ := Std.alloc_memD16 hstep hmem hsub hdv hdw
    rw [Finset.disjoint_singleton_left] at hdV hdm
    refine ⟨V.set b 1, wr m b 1 Nat.one_pos v V, ⟨_, step_alloc v V m,
      ⟨b, 1, Nat.one_pos, hdm, hbv, hdV, rfl⟩, ?_, Finset.disjoint_singleton_left.2 hdm⟩,
      erase_wr _ _ _ _ _ _⟩
    show {b} ⊆ supp (𝔸 := 𝔸)
      (((b, V.set b 1), wr m b 1 Nat.one_pos v V) : (𝔸 × RA.View 𝔸) × Mem 𝔸)
    rw [supp_prod, supp_prod, supp_name]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  | free =>
    revert a
    rintro (l : 𝔸) (h0 : (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m ≠ none) B (b : PUnit) h'
      ⟨O, hstep, hmem, hsub, -⟩ - - -
    obtain ⟨h, e, hV⟩ := free_ne_none h0
    obtain ⟨rfl, rfl⟩ := Std.free_memD16 (w := erase m) (FMap.mem_dom_of_eq_some e) hstep hmem hsub
    exact ⟨V, FMap.erase m l, ⟨_, step_free e hV, Set.mem_singleton _, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩, erase_remove m l⟩
  | flip =>
    revert a
    rintro (u : PUnit) - B (b : PUnit ⊕ PUnit) h' ⟨O, hstep, hmem, hsub, -⟩ - - -
    change (Std.machD16 𝔸).step ⟨SEOpD16.flip, u⟩ (erase m) = some O at hstep
    rw [Std.step_flip] at hstep
    obtain rfl := Option.some.inj hstep
    have hB : B = ∅ ∧ h' = erase m := by
      rcases hmem with heq | heq <;>
      · obtain ⟨e', rfl⟩ := res_eq_empty heq hsub
        exact ⟨rfl, (Prod.mk.inj e').2⟩
    obtain ⟨rfl, rfl⟩ := hB
    refine ⟨V, m, ⟨_, step_flip u V m, ?_, Finset.empty_subset _, Finset.disjoint_empty_left _⟩,
      rfl⟩
    rcases b with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem proof_race_read {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩)
    (hV : V.ts l < h.lastTs) : (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m = none :=
  step_read_race e hV

theorem proof_race_example (l : 𝔸) (v : Val 𝔸) :
    (mach 𝔸).step ⟨SEOpD16.read, (l, RA.View.zero)⟩ (ofHeap (Heap.single l v)) = none ∧
      (Std.machD16 𝔸).step ⟨SEOpD16.read, l⟩ (erase (ofHeap (Heap.single l v))) ≠ none := by
  have e : (Heap.single l v).val l = some v := by
    rw [Heap.single_val]
    exact RA.ifp rfl
  constructor
  · refine proof_race_read (h := Hist.one 1 Nat.one_pos (v, (RA.View.zero : RA.View 𝔸).set l 1)) ?_ ?_
    · rw [ofHeap_val, e]
      rfl
    · rw [Hist.lastTs_one]
      exact Nat.one_pos
  · rw [erase_ofHeap, proof_std_read e]
    exact Option.some_ne_none _

theorem proof_act_safe (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) {V : RA.View 𝔸} {p g m : Mem 𝔸}
    (hc : Cur V p) (hj : Join p g m) :
    (Std.machD16 𝔸).step ⟨k, a⟩ (erase p) ≠ none → (mach 𝔸).step ⟨k, (a, V)⟩ m ≠ none := by
  cases k with
  | read =>
    revert a
    intro (l : 𝔸) (h0 : (Std.machD16 𝔸).step ⟨SEOpD16.read, l⟩ (erase p) ≠ none)
    obtain ⟨v, ev⟩ := Std.read_ne_noneD16 h0
    obtain ⟨h, e, -⟩ := proof_exists_hist_of_erase ev
    rw [step_read (FMap.excl_join_val_left hj e) (hc l h e).2]
    exact Option.some_ne_none _
  | write =>
    obtain ⟨l, v⟩ : 𝔸 × Val 𝔸 := a
    intro (h0 : (Std.machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ (erase p) ≠ none)
    obtain ⟨h, e⟩ := proof_exists_hist (m := p) (Std.write_ne_noneD16 h0)
    rw [step_write (FMap.excl_join_val_left hj e) (h.firstTs_le_lastTs.trans (hc l h e).2)]
    exact Option.some_ne_none _
  | alloc =>
    revert a
    intro (v : Val 𝔸) _
    rw [step_alloc]
    exact Option.some_ne_none _
  | free =>
    revert a
    intro (l : 𝔸) (h0 : (Std.machD16 𝔸).step ⟨SEOpD16.free, l⟩ (erase p) ≠ none)
    obtain ⟨h, e⟩ := proof_exists_hist (m := p) (Std.free_ne_noneD16 h0)
    rw [step_free (FMap.excl_join_val_left hj e) (h.firstTs_le_lastTs.trans (hc l h e).2)]
    exact Option.some_ne_none _
  | flip =>
    revert a
    intro (u : PUnit) _
    rw [step_flip]
    exact Option.some_ne_none _

theorem proof_act_cur (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) {V : RA.View 𝔸} {p g m : Mem 𝔸}
    (hc : Cur V p) (hj : Join p g m) :
    (Std.machD16 𝔸).step ⟨k, a⟩ (erase p) ≠ none →
      ∀ (B : Finset 𝔸) (b : (Std.asigD16 𝔸).Ret k) (V' : RA.View 𝔸) (m' : Mem 𝔸),
        (mach 𝔸).ActStep ⟨k, (a, V)⟩ m B (b, V') m' →
          ∃ p', Join p' g m' ∧ Cur V' p' ∧
            supp (𝔸 := 𝔸) V' ⊆ supp a ∪ supp V ∪ supp b ∧
            supp (𝔸 := 𝔸) p' ⊆ supp a ∪ supp V ∪ supp p ∪ supp b := by
  cases k with
  | read =>
    revert a
    rintro (l : 𝔸) (h0 : (Std.machD16 𝔸).step ⟨SEOpD16.read, l⟩ (erase p) ≠ none) B (b : Val 𝔸) V' m'
      ⟨O, hstep, hmem, hsub, -⟩
    obtain ⟨v, ev⟩ := Std.read_ne_noneD16 h0
    obtain ⟨h, e, -⟩ := proof_exists_hist_of_erase ev
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := read_mem (FMap.excl_join_val_left hj e) hstep hmem hsub
    rw [RA.View.sup_eq_left (hc l h e).1]
    refine ⟨p, hj, hc, fun x hx => ?_, fun x hx => ?_⟩ <;>
    · simp only [Finset.mem_union] at hx ⊢
      tauto
  | write =>
    obtain ⟨l, v⟩ : 𝔸 × Val 𝔸 := a
    rintro (h0 : (Std.machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ (erase p) ≠ none) B (b : PUnit) V' m'
      ⟨O, hstep, hmem, hsub, -⟩
    obtain ⟨h, e⟩ := proof_exists_hist (m := p) (Std.write_ne_noneD16 h0)
    obtain ⟨-, rfl, t, ht, h1, -, rfl, rfl⟩ :=
      write_mem (FMap.excl_join_val_left hj e) hstep hmem hsub
    refine ⟨wr p l t ht v V,
      join_wr hj (FMap.excl_not_mem_right hj (FMap.mem_dom_of_eq_some e)) t ht v V,
      hc.proof_wr h1.le ht v, ?_, ?_⟩
    · show supp (𝔸 := 𝔸) (V.set l t) ⊆ supp ((l, v) : 𝔸 × Val 𝔸) ∪ supp V ∪ supp b
      intro x hx
      simp only [supp_prod, supp_name, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      have := RA.View.supp_set_subset V l t hx
      simp only [Finset.mem_insert] at this
      tauto
    · show supp (𝔸 := 𝔸) (wr p l t ht v V) ⊆
        supp ((l, v) : 𝔸 × Val 𝔸) ∪ supp V ∪ supp p ∪ supp b
      intro x hx
      simp only [supp_prod, supp_name, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      have := supp_wr_subset p l t ht v V hx
      simp only [Finset.mem_union, Finset.mem_insert] at this
      tauto
  | alloc =>
    revert a
    rintro (v : Val 𝔸) - B (b : 𝔸) V' m' ⟨O, hstep, hmem, hsub, -⟩
    change (mach 𝔸).step ⟨SEOpD16.alloc, (v, V)⟩ m = some O at hstep
    obtain ⟨rfl, hbm, -, hbV, t, ht, rfl, rfl⟩ := alloc_mem hstep hmem hsub
    rw [mem_w1 _ _ _ hj] at hbm
    refine ⟨wr p b t ht v V, join_wr hj (fun hin => hbm
        (Finset.mem_union_right _ (FMap.dom_subset_supp g hin))) t ht v V,
      hc.proof_wr (by rw [RA.View.ts_eq_zero hbV]; exact Nat.zero_le _) ht v, ?_, ?_⟩
    · show supp (𝔸 := 𝔸) (V.set b t) ⊆ supp v ∪ supp V ∪ supp b
      intro x hx
      simp only [supp_name, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      have := RA.View.supp_set_subset V b t hx
      simp only [Finset.mem_insert] at this
      tauto
    · show supp (𝔸 := 𝔸) (wr p b t ht v V) ⊆ supp v ∪ supp V ∪ supp p ∪ supp b
      intro x hx
      simp only [supp_name, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      have := supp_wr_subset p b t ht v V hx
      simp only [Finset.mem_union, Finset.mem_insert] at this
      tauto
  | free =>
    revert a
    rintro (l : 𝔸) (h0 : (Std.machD16 𝔸).step ⟨SEOpD16.free, l⟩ (erase p) ≠ none) B (b : PUnit) V' m'
      ⟨O, hstep, hmem, hsub, -⟩
    obtain ⟨h, e⟩ := proof_exists_hist (m := p) (Std.free_ne_noneD16 h0)
    obtain ⟨-, rfl, rfl, rfl⟩ := free_mem (FMap.excl_join_val_left hj e) hstep hmem hsub
    refine ⟨FMap.erase p l, FMap.join_erase_of_not_mem hj
      (FMap.excl_not_mem_right hj (FMap.mem_dom_of_eq_some e)), hc.proof_remove l,
      fun x hx => ?_, fun x hx => ?_⟩
    · simp only [Finset.mem_union] at hx ⊢
      tauto
    · have := FMap.supp_erase_subset p l hx
      simp only [Finset.mem_union] at this ⊢
      tauto
  | flip =>
    revert a
    rintro (u : PUnit) - B (b : PUnit ⊕ PUnit) V' m' ⟨O, hstep, hmem, hsub, -⟩
    change (mach 𝔸).step ⟨SEOpD16.flip, (u, V)⟩ m = some O at hstep
    obtain ⟨rfl, rfl, rfl⟩ := flip_mem hstep hmem hsub
    refine ⟨p, hj, hc, fun x hx => ?_, fun x hx => ?_⟩ <;>
    · simp only [Finset.mem_union] at hx ⊢
      tauto

theorem proof_read_view_example {l l' : 𝔸} (hne : l' ≠ l) (v : Val 𝔸) :
    ∃ V' : RA.View 𝔸, V' ≠ (RA.View.zero : RA.View 𝔸).set l 1 ∧
      (mach 𝔸).step ⟨SEOpD16.read, (l, (RA.View.zero : RA.View 𝔸).set l 1)⟩
          (FMap.single l ⟨Hist.one 1 Nat.one_pos
            (v, ((RA.View.zero : RA.View 𝔸).set l 1).set l' 7)⟩) =
        some ({Res.mk ∅ ((v, V'), FMap.single l ⟨Hist.one 1 Nat.one_pos
            (v, ((RA.View.zero : RA.View 𝔸).set l 1).set l' 7)⟩)} :
          Set (Res 𝔸 ((Val 𝔸 × RA.View 𝔸) × Mem 𝔸))) := by
  refine ⟨(RA.View.zero : RA.View 𝔸).set l 1 ⊔ ((RA.View.zero : RA.View 𝔸).set l 1).set l' 7,
    fun h => ?_, ?_⟩
  · have := congrArg (fun W : RA.View 𝔸 => W.ts l') h
    simp only [RA.View.sup_ts, RA.View.set_ts_self, RA.View.set_ts_ne _ _ hne,
      RA.View.zero_ts] at this
    exact absurd this (by decide)
  · have := step_read (l := l) (V := (RA.View.zero : RA.View 𝔸).set l 1)
      (h := Hist.one 1 Nat.one_pos (v, ((RA.View.zero : RA.View 𝔸).set l 1).set l' 7))
      (FMap.val_single_self l _) (by rw [Hist.lastTs_one, RA.View.set_ts_self])
    rw [Hist.lastVal_one, Hist.lastVw_one] at this
    exact this

end RAV

end SSA
