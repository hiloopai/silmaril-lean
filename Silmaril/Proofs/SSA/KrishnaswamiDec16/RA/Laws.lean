module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Laws.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Laws.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_join_swap {W : Type} [SepAlg W] {a b g u r n n' : W} (hu : Join g b u) (hn : Join a u n)
    (hr : Join g a r) (hn' : Join b r n') : n = n' := by
  obtain ⟨c, hc, hgc⟩ := join_assoc hu (join_comm hn)
  obtain ⟨c', hc', hgc'⟩ := join_assoc hr (join_comm hn')
  obtain rfl := join_func hc (join_comm hc')
  exact join_func hgc hgc'

theorem proof_ne_none_of_eq_some {α : Type*} {x : Option α} {a : α} (h : x = some a) : x ≠ none := by
  rw [h]
  exact Option.some_ne_none a

omit [Infinite 𝔸] in
theorem proof_set_set (V : RA.View 𝔸) (l : 𝔸) (t t' : ℕ) : (V.set l t).set l t' = V.set l t' :=
  RA.View.ext_ts (funext fun a => by
    by_cases h : a = l
    · rw [h, RA.View.set_ts_self, RA.View.set_ts_self]
    · rw [RA.View.set_ts_ne _ _ h, RA.View.set_ts_ne _ _ h, RA.View.set_ts_ne _ _ h])

omit [Infinite 𝔸] in
theorem proof_wr_wr (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸) (V : RA.View 𝔸) (t' : ℕ)
    (ht' : 0 < t') (v' : Val 𝔸) (V' : RA.View 𝔸) :
    wr (wr m l t ht v V) l t' ht' v' V' = wr m l t' ht' v' V' := by
  refine FMap.ext_val (funext fun a => ?_)
  by_cases h : a = l
  · rw [h, wr_val_self, wr_val_self]
  · rw [wr_val_of_ne _ h, wr_val_of_ne _ h, wr_val_of_ne _ h]

omit [Infinite 𝔸] in
theorem proof_wr_set (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸) (V : RA.View 𝔸) (s : ℕ) :
    wr m l t ht v (V.set l s) = wr m l t ht v V := by
  unfold wr
  rw [proof_set_set]

omit [Infinite 𝔸] in
theorem proof_remove_wr (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸) (V : RA.View 𝔸) :
    FMap.erase (wr m l t ht v V) l = FMap.erase m l := by
  refine FMap.ext_val (funext fun a => ?_)
  by_cases h : a = l
  · rw [h, FMap.val_erase_self, FMap.val_erase_self]
  · rw [FMap.val_erase_of_ne _ h, FMap.val_erase_of_ne _ h, wr_val_of_ne _ h]

omit [Infinite 𝔸] in
theorem proof_remove_of_not_mem {m : Mem 𝔸} {l : 𝔸} (hl : l ∉ m.dom) : FMap.erase m l = m := by
  refine FMap.ext_val (funext fun a => ?_)
  by_cases h : a = l
  · rw [h, FMap.val_erase_self, FMap.val_eq_none hl]
  · rw [FMap.val_erase_of_ne _ h]

omit [Infinite 𝔸] in
theorem proof_heap_set_self {w : Heap 𝔸} {l : 𝔸} {v : Val 𝔸} (e : w.val l = some v) : w.set l v = w := by
  refine Heap.ext_val (funext fun a => ?_)
  rw [Heap.set_val]
  by_cases h : a = l
  · rw [RA.ifp h, h, e]
  · rw [RA.ifn h]

theorem proof_part_val {p' g m' : Mem 𝔸} (hj : Join p' g m') {l : 𝔸} {c : Excl (Hist 𝔸)}
    (e : m'.val l = some c) (hg : l ∉ g.dom) : p'.val l = some c :=
  (FMap.excl_join_val hj e).resolve_right fun e' => hg (FMap.mem_dom_of_eq_some e')

theorem proof_mk_of_disjoint {X : Type} [Nominal 𝔸 X] {B : Finset 𝔸} {x : X}
    (h : Disjoint B (supp (𝔸 := 𝔸) x)) : Res.mk B x = Res.mk ∅ x := by
  rw [← Res.mk_inter_supp B x, Finset.disjoint_iff_inter_eq_empty.1 h]

theorem proof_split_cells {p : Mem 𝔸} {l l' : 𝔸} (hl : l ∈ p.dom) (hl' : l' ∈ p.dom) (hne : l ≠ l') :
    ∃ p₁ p₂ : Mem 𝔸, Join p₁ p₂ p ∧ l ∈ p₁.dom ∧ l' ∈ p₂.dom := by
  refine ⟨p.restrict {l}, p.restrict (p.dom.erase l), FMap.excl_join_restrict ?_ ?_, ?_, ?_⟩
  · exact Finset.disjoint_singleton_left.2 (Finset.notMem_erase l p.dom)
  · ext a
    rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · intro ha
      by_cases h : a = l
      · exact Or.inl h
      · exact Or.inr ⟨h, ha⟩
    · rintro (h | ⟨-, ha⟩)
      · rw [h]
        exact hl
      · exact ha
  · rw [FMap.dom_restrict]
    exact Finset.mem_inter.2 ⟨hl, Finset.mem_singleton_self l⟩
  · rw [FMap.dom_restrict]
    exact Finset.mem_inter.2 ⟨hl', Finset.mem_erase.2 ⟨hne.symm, hl'⟩⟩

theorem proof_std_read_ne {p : Mem 𝔸} {l : 𝔸} (hl : l ∈ p.dom) :
    (Std.machD16 𝔸).step ⟨SEOpD16.read, l⟩ (erase p) ≠ none := by
  obtain ⟨h, e⟩ := exists_hist hl
  rw [std_read (erase_val_some e)]
  exact Option.some_ne_none _

theorem proof_std_write_ne {p : Mem 𝔸} {l : 𝔸} (hl : l ∈ p.dom) (w : Val 𝔸) :
    (Std.machD16 𝔸).step ⟨SEOpD16.write, (l, w)⟩ (erase p) ≠ none := by
  rw [std_write (w := erase p) hl w]
  exact Option.some_ne_none _

theorem proof_std_free_ne {p : Mem 𝔸} {l : 𝔸} (hl : l ∈ p.dom) :
    (Std.machD16 𝔸).step ⟨SEOpD16.free, l⟩ (erase p) ≠ none := by
  rw [std_free (w := erase p) hl]
  exact Option.some_ne_none _

theorem proof_std_alloc_ne (p : Mem 𝔸) (w : Val 𝔸) :
    (Std.machD16 𝔸).step ⟨SEOpD16.alloc, w⟩ (erase p) ≠ none := by
  rw [Std.step_allocD16]
  exact Option.some_ne_none _

theorem proof_actStep_binder (k : (Std.asigD16 𝔸).Kind) (hk : k ≠ SEOpD16.alloc) (a : (Std.asigD16 𝔸).Arg k)
    (V : RA.View 𝔸) (m : Mem 𝔸) :
    ∀ (B : Finset 𝔸) (b : (Std.asigD16 𝔸).Ret k) (V' : RA.View 𝔸) (m' : Mem 𝔸),
      (mach 𝔸).ActStep ⟨k, (a, V)⟩ m B (b, V') m' → B = ∅ := by
  cases k with
  | read =>
    revert a
    rintro (l : 𝔸) B (b : Val 𝔸) V' m' ⟨O, hstep, hmem, hsub, -⟩
    change (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m = some O at hstep
    obtain ⟨h, e, -⟩ := read_ne_none (proof_ne_none_of_eq_some hstep)
    exact (read_mem e hstep hmem hsub).2.1
  | write =>
    obtain ⟨l, v⟩ : 𝔸 × Val 𝔸 := a
    rintro B (b : PUnit) V' m' ⟨O, hstep, hmem, hsub, -⟩
    change (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m = some O at hstep
    obtain ⟨h, e, -⟩ := write_ne_none (proof_ne_none_of_eq_some hstep)
    exact (write_mem e hstep hmem hsub).2.1
  | alloc => exact (hk rfl).elim
  | free =>
    revert a
    rintro (l : 𝔸) B (b : PUnit) V' m' ⟨O, hstep, hmem, hsub, -⟩
    change (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m = some O at hstep
    obtain ⟨h, e, -⟩ := free_ne_none (proof_ne_none_of_eq_some hstep)
    exact (free_mem e hstep hmem hsub).2.1
  | flip =>
    revert a
    rintro (u : PUnit) B (b : PUnit ⊕ PUnit) V' m' ⟨O, hstep, hmem, hsub, -⟩
    change (mach 𝔸).step ⟨SEOpD16.flip, (u, V)⟩ m = some O at hstep
    exact (flip_mem hstep hmem hsub).1

theorem proof_transfer (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) {V V₂ V' : RA.View 𝔸}
    {p p' g m m' g₂ m₂ : Mem 𝔸} {b : (Std.asigD16 𝔸).Ret k} (hc₂ : Cur V₂ p)
    (h0 : (Std.machD16 𝔸).step ⟨k, a⟩ (erase p) ≠ none) (hj : Join p g m)
    (hs : (mach 𝔸).ActStep ⟨k, (a, V)⟩ m ∅ (b, V') m') (hj' : Join p' g m')
    (hj₂ : Join p g₂ m₂) :
    ∃ (V₂' : RA.View 𝔸) (p₂' m₂' : Mem 𝔸), (mach 𝔸).ActStep ⟨k, (a, V₂)⟩ m₂ ∅ (b, V₂') m₂' ∧
      Join p₂' g₂ m₂' ∧ Cur V₂' p₂' ∧ V₂ ≤ V₂' ∧ erase p₂' = erase p' := by
  obtain ⟨⟨O, hstep, hmem, hsub, hdw⟩, -⟩ := act_erase k a V m ∅ b V' m' hs
  obtain ⟨w₂', O₂, hjw, hstep₂, hmem₂⟩ := (Std.localActD16 (⟨k, a⟩ : (Std.asigD16 𝔸).Act)).move h0
    (erase_join hj) hstep hmem hsub (Finset.disjoint_empty_left _) hdw (erase_join hj')
    (erase_join hj₂) (Finset.disjoint_empty_left _)
  obtain ⟨V₂', m₂', hs₂, rfl⟩ := act_lift k a V₂ m₂ (act_safe k a hc₂ hj₂ h0) ∅ b w₂'
    ⟨O₂, hstep₂, hmem₂, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
  obtain ⟨p₂', hj₂', hc₂', -⟩ := act_cur k a hc₂ hj₂ h0 ∅ b V₂' m₂' hs₂
  exact ⟨V₂', p₂', m₂', hs₂, hj₂', hc₂', (act_erase k a V₂ m₂ ∅ b V₂' m₂' hs₂).2,
    join_cancel (erase_join hj₂') hjw⟩

namespace Code

variable {X Y : Type}

theorem proof_safeAt_ret (x : X) {D : Finset 𝔸} {V : RA.View 𝔸} {p : Mem 𝔸} (hc : Cur V p) :
    (ret x : Code 𝔸 X).SafeAt D V p := fun g m hj =>
  ⟨id, by
    rintro B x' V' m' ⟨-, -, rfl, rfl⟩
    exact ⟨p, hj, hc, le_rfl⟩⟩

theorem proof_safeAt_act (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) {D : Finset 𝔸}
    {V : RA.View 𝔸} {p : Mem 𝔸} (hc : Cur V p)
    (h0 : (Std.machD16 𝔸).step ⟨k, a⟩ (erase p) ≠ none) : (act k a).SafeAt D V p := fun g m hj =>
  ⟨act_safe k a hc hj h0, fun B b V' m' hs => by
    obtain ⟨p', hj', hc', -⟩ := act_cur k a hc hj h0 B b V' m' hs.1
    exact ⟨p', hj', hc', (act_erase k a V m B b V' m' hs.1).2⟩⟩

theorem SafeAt.proof_bind [Nominal 𝔸 X] {c : Code 𝔸 X} {f : X → Code 𝔸 Y} {D : Finset 𝔸}
    {V : RA.View 𝔸} {p : Mem 𝔸} (h : c.SafeAt D V p)
    (hf : ∀ g m, Join p g m → ∀ B x V' m' p', c.ends D V m B x V' m' → Join p' g m' → Cur V' p' →
      V ≤ V' → (f x).SafeAt (D ∪ supp (𝔸 := 𝔸) x) V' p') : (c.bind f).SafeAt D V p := by
  intro g m hj
  obtain ⟨h1, h2⟩ := h g m hj
  refine ⟨?_, ?_⟩
  · rintro (hf0 | ⟨B, x, V', m', he, hf0⟩)
    · exact h1 hf0
    · obtain ⟨p', hj', hc', hV⟩ := h2 B x V' m' he
      exact (hf g m hj B x V' m' p' he hj' hc' hV g m' hj').1 hf0
  · rintro B y V'' m'' ⟨B₁, B₂, x, V', m', he, he', -⟩
    obtain ⟨p', hj', hc', hV⟩ := h2 B₁ x V' m' he
    obtain ⟨p'', hj'', hc'', hV'⟩ :=
      (hf g m hj B₁ x V' m' p' he hj' hc' hV g m' hj').2 B₂ y V'' m'' he'
    exact ⟨p'', hj'', hc'', hV.trans hV'⟩

theorem SafeAt.proof_map {c : Code 𝔸 X} {D : Finset 𝔸} {V : RA.View 𝔸} {p : Mem 𝔸} (f : X → Y)
    (h : c.SafeAt D V p) : (c.map f).SafeAt D V p := fun g m hj =>
  ⟨(h g m hj).1, by
    rintro B y V' m' ⟨x, he, -⟩
    exact (h g m hj).2 B x V' m' he⟩

theorem SafeAt.proof_frame {c : Code 𝔸 X} {D : Finset 𝔸} {V : RA.View 𝔸} {p₁ p₂ p : Mem 𝔸}
    (h : c.SafeAt D V p₁) (hp : Join p₁ p₂ p) (hc₂ : Cur V p₂) : c.SafeAt D V p := by
  intro g m hj
  obtain ⟨q, hq, hm⟩ := join_assoc hp hj
  obtain ⟨h1, h2⟩ := h q m hm
  refine ⟨h1, fun B x V' m' he => ?_⟩
  obtain ⟨p₁', hj', hc', hV⟩ := h2 B x V' m' he
  obtain ⟨p', hp', hm'⟩ := join_unassoc hq hj'
  exact ⟨p', hm', (cur_join hp').2 ⟨hc', hc₂.mono hV⟩, hV⟩

theorem proof_erased_congr [Nominal 𝔸 X] {c c' : Code 𝔸 X} {D : Finset 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸}
    (h : ∀ B x V' m', c.ends D V m B x V' m' ↔ c'.ends D V m B x V' m') :
    c.erased D V m = c'.erased D V m := by
  ext o
  constructor
  · rintro ⟨B, x, V', m', he, rfl⟩
    exact ⟨B, x, V', m', (h B x V' m').1 he, rfl⟩
  · rintro ⟨B, x, V', m', he, rfl⟩
    exact ⟨B, x, V', m', (h B x V' m').2 he, rfl⟩

theorem proof_erased_ret [Nominal 𝔸 X] (x : X) (D : Finset 𝔸) (V : RA.View 𝔸) (m : Mem 𝔸) :
    (ret x : Code 𝔸 X).erased D V m = {Res.mk ∅ (x, erase m)} := by
  ext o
  constructor
  · rintro ⟨B, x', V', m', ⟨rfl, rfl, -, rfl⟩, rfl⟩
    exact Set.mem_singleton _
  · intro ho
    exact ⟨∅, x, V, m, ⟨rfl, rfl, rfl, rfl⟩, Set.mem_singleton_iff.1 ho⟩

theorem proof_erased_eq_singleton [Nominal 𝔸 X] {c : Code 𝔸 X} {D : Finset 𝔸} {V : RA.View 𝔸}
    {m : Mem 𝔸} {o : Res 𝔸 (X × Heap 𝔸)} (hne : ∃ B x V' m', c.ends D V m B x V' m')
    (hall : ∀ B x V' m', c.ends D V m B x V' m' → Res.mk B (x, erase m') = o) :
    c.erased D V m = {o} := by
  ext o'
  constructor
  · rintro ⟨B, x, V', m', he, rfl⟩
    exact hall B x V' m' he
  · intro ho
    obtain ⟨B, x, V', m', he⟩ := hne
    exact ⟨B, x, V', m', he, (Set.mem_singleton_iff.1 ho).trans (hall B x V' m' he).symm⟩

theorem proof_erased_act (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) (D : Finset 𝔸)
    (V : RA.View 𝔸) (m : Mem 𝔸) (h0 : (mach 𝔸).step ⟨k, (a, V)⟩ m ≠ none) :
    (Std.machD16 𝔸).step ⟨k, a⟩ (erase m) = some ((act k a).erased D V m) := by
  obtain ⟨O', hstep⟩ := Option.ne_none_iff_exists'.1 h0
  have key : (act k a).erased D V m = (over 𝔸).eraseOut k '' O' := by
    ext o
    constructor
    · rintro ⟨B, b, V', m', ⟨⟨O₂, hstep₂, hmem, -, -⟩, -⟩, rfl⟩
      obtain rfl : O₂ = O' := Option.some.inj (hstep₂.symm.trans hstep)
      exact ⟨_, hmem, rfl⟩
    · rintro ⟨o', ho', rfl⟩
      obtain ⟨B, ⟨⟨b, V'⟩, m'⟩, rfl, hd⟩ := Res.exists_rep_disjoint o' (supp m ∪ D)
      rw [Finset.disjoint_union_right] at hd
      have e := Res.mk_inter_supp (𝔸 := 𝔸) B
        (((b, V'), m') : ((Std.asigD16 𝔸).Ret k × RA.View 𝔸) × Mem 𝔸)
      exact ⟨B ∩ supp (𝔸 := 𝔸) (((b, V'), m') : ((Std.asigD16 𝔸).Ret k × RA.View 𝔸) × Mem 𝔸), b, V',
        m', ⟨⟨O', hstep, (congrArg (fun o => o ∈ O') e).mpr ho', Finset.inter_subset_right,
          Finset.disjoint_of_subset_left Finset.inter_subset_left hd.1⟩,
          Finset.disjoint_of_subset_left Finset.inter_subset_left hd.2⟩,
        (congrArg ((over 𝔸).eraseOut k) e).symm⟩
  rw [key]
  exact (over 𝔸).step_erase k a V m hstep

end Code

open Code

variable {D : Finset 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {B : Finset 𝔸} {l : 𝔸} {h : Hist 𝔸}

theorem proof_read_ends {x : Val 𝔸} (e : m.val l = some ⟨h⟩) :
    (read l).ends D V m B x V' m' ↔
      h.lastTs ≤ V.ts l ∧ B = ∅ ∧ x = h.lastVal ∧ V' = V ⊔ h.lastVw ∧ m' = m := by
  constructor
  · rintro ⟨⟨O, hstep, hmem, hsub, -⟩, -⟩
    exact read_mem e hstep hmem hsub
  · rintro ⟨hV, rfl, rfl, rfl, rfl⟩
    exact ⟨⟨_, step_read e hV, Set.mem_singleton _, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _⟩

theorem proof_write_ends {x : PUnit} {w : Val 𝔸} (e : m.val l = some ⟨h⟩) :
    (write l w).ends D V m B x V' m' ↔ h.firstTs ≤ V.ts l ∧ B = ∅ ∧
      ∃ t, ∃ ht : 0 < t, V.ts l < t ∧ h.lastTs < t ∧ V' = V.set l t ∧ m' = wr m l t ht w V := by
  constructor
  · rintro ⟨⟨O, hstep, hmem, hsub, -⟩, -⟩
    exact write_mem e hstep hmem hsub
  · rintro ⟨hV, rfl, t, ht, h1, h2, rfl, rfl⟩
    exact ⟨⟨_, step_write e hV, ⟨t, ht, h1, h2, rfl⟩, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _⟩

theorem proof_free_ends {x : PUnit} (e : m.val l = some ⟨h⟩) :
    (free l).ends D V m B x V' m' ↔
      h.firstTs ≤ V.ts l ∧ B = ∅ ∧ V' = V ∧ m' = FMap.erase m l := by
  constructor
  · rintro ⟨⟨O, hstep, hmem, hsub, -⟩, -⟩
    exact free_mem e hstep hmem hsub
  · rintro ⟨hV, rfl, rfl, rfl⟩
    exact ⟨⟨_, step_free e hV, Set.mem_singleton _, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _⟩

theorem proof_alloc_ends {x : 𝔸} {w : Val 𝔸} :
    (alloc w).ends D V m B x V' m' ↔ B = {x} ∧ x ∉ supp (𝔸 := 𝔸) m ∧ x ∉ supp (𝔸 := 𝔸) w ∧
      x ∉ supp (𝔸 := 𝔸) V ∧ x ∉ D ∧ ∃ t, ∃ ht : 0 < t, V' = V.set x t ∧ m' = wr m x t ht w V := by
  constructor
  · rintro ⟨⟨O, hstep, hmem, hsub, -⟩, hD⟩
    obtain ⟨rfl, hm, hw, hV, ht⟩ := alloc_mem hstep hmem hsub
    exact ⟨rfl, hm, hw, hV, Finset.disjoint_singleton_left.1 hD, ht⟩
  · rintro ⟨rfl, hm, hw, hV, hD, t, ht, rfl, rfl⟩
    refine ⟨⟨_, step_alloc w V m, ⟨x, t, ht, hm, hw, hV, rfl⟩, ?_,
      Finset.disjoint_singleton_left.2 hm⟩, Finset.disjoint_singleton_left.2 hD⟩
    show {x} ⊆ supp (𝔸 := 𝔸) (((x, V.set x t), wr m x t ht w V) : (𝔸 × RA.View 𝔸) × Mem 𝔸)
    rw [supp_prod, supp_prod, supp_name]
    exact Finset.subset_union_left.trans Finset.subset_union_left

theorem proof_write_hist {x : PUnit} {w : Val 𝔸} (he : (write l w).ends D V m B x V' m') :
    ∃ h, m.val l = some ⟨h⟩ := by
  obtain ⟨⟨O, hstep, -⟩, -⟩ := he
  obtain ⟨h, e, -⟩ := write_ne_none (proof_ne_none_of_eq_some hstep)
  exact ⟨h, e⟩

theorem proof_write_end (D : Finset 𝔸) (w : Val 𝔸) (e : m.val l = some ⟨h⟩) (hV : h.firstTs ≤ V.ts l)
    {t : ℕ} (ht : 0 < t) (h1 : V.ts l < t) (h2 : h.lastTs < t) :
    (write l w).ends D V m ∅ PUnit.unit (V.set l t) (wr m l t ht w V) :=
  (proof_write_ends e).2 ⟨hV, rfl, t, ht, h1, h2, rfl, rfl⟩

theorem proof_erased_write (D : Finset 𝔸) (w : Val 𝔸) (e : m.val l = some ⟨h⟩)
    (hV : h.firstTs ≤ V.ts l) :
    (write l w).erased D V m = {Res.mk ∅ (PUnit.unit, (erase m).set l w)} := by
  refine proof_erased_eq_singleton ⟨∅, PUnit.unit, _, _, proof_write_end D w e hV (Nat.succ_pos _)
    (Nat.lt_succ_of_le (le_max_left (V.ts l) h.lastTs))
    (Nat.lt_succ_of_le (le_max_right (V.ts l) h.lastTs))⟩ ?_
  intro B x V' m' he
  obtain ⟨-, rfl, t, ht, -, -, rfl, rfl⟩ := (proof_write_ends e).1 he
  rw [erase_wr]

theorem proof_erased_free (D : Finset 𝔸) (e : m.val l = some ⟨h⟩) (hV : h.firstTs ≤ V.ts l) :
    (free l).erased D V m = {Res.mk ∅ (PUnit.unit, (erase m).erase l)} := by
  refine proof_erased_eq_singleton ⟨∅, PUnit.unit, _, _, (proof_free_ends e).2 ⟨hV, rfl, rfl, rfl⟩⟩ ?_
  intro B x V' m' he
  obtain ⟨-, rfl, rfl, rfl⟩ := (proof_free_ends e).1 he
  rw [erase_remove]

theorem proof_read_ends_cur {p g : Mem 𝔸} (hc : Cur V p) (hj : Join p g m) (e : p.val l = some ⟨h⟩)
    {x : Val 𝔸} :
    (read l).ends D V m B x V' m' ↔ (ret h.lastVal : Code 𝔸 (Val 𝔸)).ends D V m B x V' m' := by
  rw [proof_read_ends (FMap.excl_join_val_left hj e), RA.View.sup_eq_left (hc l h e).1]
  exact ⟨fun ⟨_, h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ =>
    ⟨(hc l h e).2, h1, h2, h3, h4⟩⟩

theorem proof_law_read (D : Finset 𝔸) {p : Mem 𝔸} (hc : Cur V p) {w : Val 𝔸}
    (hl : (erase p).val l = some w) : EqAt (read l) (ret w) D V p := by
  obtain ⟨h, e, rfl⟩ := exists_hist_of_erase hl
  exact
    { left := proof_safeAt_act SEOpD16.read l hc (proof_std_read_ne (FMap.mem_dom_of_eq_some e))
      right := proof_safeAt_ret _ hc
      erased := fun g m hj => proof_erased_congr fun B x V' m' => proof_read_ends_cur hc hj e }

theorem proof_law_write_same (D : Finset 𝔸) {p : Mem 𝔸} (hc : Cur V p) {w : Val 𝔸}
    (hl : (erase p).val l = some w) : EqAt (write l w) (ret PUnit.unit) D V p := by
  obtain ⟨h, e, rfl⟩ := exists_hist_of_erase hl
  have hd : l ∈ p.dom := FMap.mem_dom_of_eq_some e
  refine
    { left := proof_safeAt_act SEOpD16.write (l, h.lastVal) hc (proof_std_write_ne hd _)
      right := proof_safeAt_ret _ hc
      erased := fun g m hj => ?_ }
  have em := FMap.excl_join_val_left hj e
  rw [proof_erased_write D h.lastVal em (h.firstTs_le_lastTs.trans (hc l h e).2), Code.proof_erased_ret,
    proof_heap_set_self (erase_val_some em)]

theorem proof_write_same_states {x : PUnit} {w : Val 𝔸} (he : (write l w).ends D V m B x V' m') :
    V' ≠ V ∧ m' ≠ m := by
  obtain ⟨h, e⟩ := proof_write_hist he
  obtain ⟨-, -, t, ht, h1, h2, rfl, rfl⟩ := (proof_write_ends e).1 he
  constructor
  · intro hV
    have := congrArg (fun W : RA.View 𝔸 => W.ts l) hV
    simp only [RA.View.set_ts_self] at this
    omega
  · intro hm
    have h3 : (wr m l t ht w V).val l = m.val l := by rw [hm]
    rw [wr_val_self, e] at h3
    have h4 := congrArg Hist.lastTs (Excl.mk.inj (Option.some.inj h3))
    rw [Hist.lastTs_one] at h4
    omega

theorem proof_write_write_ends {x : PUnit} (e : m.val l = some ⟨h⟩) (w w' : Val 𝔸) :
    ((write l w).bind fun _ => write l w').ends D V m B x V' m' ↔ h.firstTs ≤ V.ts l ∧ B = ∅ ∧
      ∃ t, ∃ ht : 0 < t, V.ts l + 2 ≤ t ∧ h.lastTs + 2 ≤ t ∧ V' = V.set l t ∧
        m' = wr m l t ht w' V := by
  constructor
  · rintro ⟨B₁, B₂, u, V₁, m₁, he₁, he₂, rfl⟩
    obtain ⟨hV, rfl, t₁, ht₁, h1, h2, rfl, rfl⟩ := (proof_write_ends e).1 he₁
    obtain ⟨-, rfl, t₂, ht₂, h3, -, rfl, rfl⟩ :=
      (proof_write_ends (wr_val_self m l t₁ ht₁ w V)).1 he₂
    rw [RA.View.set_ts_self] at h3
    refine ⟨hV, Finset.union_empty _, t₂, ht₂, by omega, by omega, proof_set_set V l t₁ t₂, ?_⟩
    rw [proof_wr_wr, proof_wr_set]
  · rintro ⟨hV, rfl, t, ht, h1, h2, rfl, rfl⟩
    have ht₁ : 0 < t - 1 := by omega
    refine ⟨∅, ∅, PUnit.unit, V.set l (t - 1), wr m l (t - 1) ht₁ w V,
      proof_write_end D w e hV ht₁ (by omega) (by omega), ?_, (Finset.union_empty _).symm⟩
    refine (proof_write_ends (wr_val_self m l (t - 1) ht₁ w V)).2
      ⟨?_, rfl, t, ht, ?_, ?_, (proof_set_set V l (t - 1) t).symm, ?_⟩
    · rw [Hist.firstTs_one, RA.View.set_ts_self]
    · rw [RA.View.set_ts_self]
      omega
    · rw [Hist.lastTs_one]
      omega
    · rw [proof_wr_wr, proof_wr_set]

theorem proof_law_write_write (D : Finset 𝔸) {p : Mem 𝔸} (hc : Cur V p) (hl : l ∈ p.dom)
    (w w' : Val 𝔸) : EqAt ((write l w).bind fun _ => write l w') (write l w') D V p := by
  obtain ⟨h, e⟩ := exists_hist hl
  refine
    { left := SafeAt.proof_bind (proof_safeAt_act SEOpD16.write (l, w) hc (proof_std_write_ne hl w))
        fun g m hj B x V' m' p' he hj' hc' _ => ?_
      right := proof_safeAt_act SEOpD16.write (l, w') hc (proof_std_write_ne hl w')
      erased := fun g m hj => ?_ }
  · obtain ⟨-, -, t, ht, -, -, -, rfl⟩ := (proof_write_ends (FMap.excl_join_val_left hj e)).1 he
    exact proof_safeAt_act SEOpD16.write (l, w') hc' (proof_std_write_ne (FMap.mem_dom_of_eq_some
      (proof_part_val hj' (wr_val_self m l t ht w V) (FMap.excl_not_mem_right hj hl))) w')
  · have em := FMap.excl_join_val_left hj e
    have hV : h.firstTs ≤ V.ts l := h.firstTs_le_lastTs.trans (hc l h e).2
    rw [proof_erased_write D w' em hV]
    refine proof_erased_eq_singleton ⟨∅, PUnit.unit, _, _, (proof_write_write_ends em w w').2
      ⟨hV, rfl, V.ts l + h.lastTs + 2, by omega, by omega, by omega, rfl, rfl⟩⟩ ?_
    intro B x V' m' he
    obtain ⟨-, rfl, t, ht, -, -, rfl, rfl⟩ := (proof_write_write_ends em w w').1 he
    rw [erase_wr]

theorem proof_write_free_ends {x : PUnit} (e : m.val l = some ⟨h⟩) (w : Val 𝔸) :
    ((write l w).bind fun _ => free l).ends D V m B x V' m' ↔ h.firstTs ≤ V.ts l ∧ B = ∅ ∧
      ∃ t, V.ts l < t ∧ h.lastTs < t ∧ V' = V.set l t ∧ m' = FMap.erase m l := by
  constructor
  · rintro ⟨B₁, B₂, u, V₁, m₁, he₁, he₂, rfl⟩
    obtain ⟨hV, rfl, t, ht, h1, h2, rfl, rfl⟩ := (proof_write_ends e).1 he₁
    obtain ⟨-, rfl, rfl, rfl⟩ := (proof_free_ends (wr_val_self m l t ht w V)).1 he₂
    exact ⟨hV, Finset.union_empty _, t, h1, h2, rfl, proof_remove_wr m l t ht w V⟩
  · rintro ⟨hV, rfl, t, h1, h2, rfl, rfl⟩
    have ht : 0 < t := by omega
    refine ⟨∅, ∅, PUnit.unit, V.set l t, wr m l t ht w V, proof_write_end D w e hV ht h1 h2,
      (proof_free_ends (wr_val_self m l t ht w V)).2 ⟨?_, rfl, rfl, (proof_remove_wr m l t ht w V).symm⟩,
      (Finset.union_empty _).symm⟩
    rw [Hist.firstTs_one, RA.View.set_ts_self]

theorem proof_law_write_free (D : Finset 𝔸) {p : Mem 𝔸} (hc : Cur V p) (hl : l ∈ p.dom) (w : Val 𝔸) :
    EqAt ((write l w).bind fun _ => free l) (free l) D V p := by
  obtain ⟨h, e⟩ := exists_hist hl
  refine
    { left := SafeAt.proof_bind (proof_safeAt_act SEOpD16.write (l, w) hc (proof_std_write_ne hl w))
        fun g m hj B x V' m' p' he hj' hc' _ => ?_
      right := proof_safeAt_act SEOpD16.free l hc (proof_std_free_ne hl)
      erased := fun g m hj => ?_ }
  · obtain ⟨-, -, t, ht, -, -, -, rfl⟩ := (proof_write_ends (FMap.excl_join_val_left hj e)).1 he
    exact proof_safeAt_act SEOpD16.free l hc' (proof_std_free_ne (FMap.mem_dom_of_eq_some
      (proof_part_val hj' (wr_val_self m l t ht w V) (FMap.excl_not_mem_right hj hl))))
  · have em := FMap.excl_join_val_left hj e
    have hV : h.firstTs ≤ V.ts l := h.firstTs_le_lastTs.trans (hc l h e).2
    rw [proof_erased_free D em hV]
    refine proof_erased_eq_singleton ⟨∅, PUnit.unit, _, _, (proof_write_free_ends em w).2
      ⟨hV, rfl, V.ts l + h.lastTs + 1, by omega, by omega, rfl, rfl⟩⟩ ?_
    intro B x V' m' he
    obtain ⟨-, rfl, t, -, -, rfl, rfl⟩ := (proof_write_free_ends em w).1 he
    rw [erase_remove]

theorem proof_write_free_view {x x' : PUnit} {B' : Finset 𝔸} {V'' : RA.View 𝔸} {m'' : Mem 𝔸}
    (w : Val 𝔸) (he : ((write l w).bind fun _ => free l).ends D V m B x V' m')
    (he' : (free l).ends D V m B' x' V'' m'') : m' = m'' ∧ V' ≠ V'' := by
  obtain ⟨B₁, B₂, u, V₁, m₁, he₁, -, -⟩ := id he
  obtain ⟨h, e⟩ := proof_write_hist he₁
  obtain ⟨-, -, t, h1, -, rfl, rfl⟩ := (proof_write_free_ends e w).1 he
  obtain ⟨-, -, rfl, rfl⟩ := (proof_free_ends e).1 he'
  refine ⟨rfl, fun hV => ?_⟩
  have := congrArg (fun W : RA.View 𝔸 => W.ts l) hV
  simp only [RA.View.set_ts_self] at this
  omega

theorem proof_alloc_write_ends {x : 𝔸} (w w' : Val 𝔸) :
    ((alloc w).bind fun x => (write x w').map fun _ => x).ends D V m B x V' m' ↔
      B = {x} ∧ x ∉ supp (𝔸 := 𝔸) m ∧ x ∉ supp (𝔸 := 𝔸) w ∧ x ∉ supp (𝔸 := 𝔸) V ∧ x ∉ D ∧
        ∃ t, ∃ ht : 0 < t, 2 ≤ t ∧ V' = V.set x t ∧ m' = wr m x t ht w' V := by
  constructor
  · rintro ⟨B₁, B₂, x₁, V₁, m₁, he₁, ⟨u, he₂, rfl⟩, rfl⟩
    obtain ⟨rfl, hm, hw, hV, hD, t₁, ht₁, rfl, rfl⟩ := proof_alloc_ends.1 he₁
    obtain ⟨-, rfl, t₂, ht₂, h3, -, rfl, rfl⟩ :=
      (proof_write_ends (wr_val_self m x t₁ ht₁ w V)).1 he₂
    rw [RA.View.set_ts_self] at h3
    refine ⟨Finset.union_empty _, hm, hw, hV, hD, t₂, ht₂, by omega, proof_set_set V x t₁ t₂, ?_⟩
    rw [proof_wr_wr, proof_wr_set]
  · rintro ⟨rfl, hm, hw, hV, hD, t, ht, h2, rfl, rfl⟩
    refine ⟨{x}, ∅, x, V.set x 1, wr m x 1 Nat.one_pos w V,
      proof_alloc_ends.2 ⟨rfl, hm, hw, hV, hD, 1, Nat.one_pos, rfl, rfl⟩, ⟨PUnit.unit, ?_, rfl⟩,
      (Finset.union_empty _).symm⟩
    refine (proof_write_ends (wr_val_self m x 1 Nat.one_pos w V)).2
      ⟨?_, rfl, t, ht, ?_, ?_, (proof_set_set V x 1 t).symm, ?_⟩
    · rw [Hist.firstTs_one, RA.View.set_ts_self]
    · rw [RA.View.set_ts_self]
      omega
    · rw [Hist.lastTs_one]
      omega
    · rw [proof_wr_wr, proof_wr_set]

theorem proof_law_alloc_write {D : Finset 𝔸} {p : Mem 𝔸} (hc : Cur V p) {w w' : Val 𝔸}
    (hD : supp (𝔸 := 𝔸) w ⊆ D) (hD' : supp (𝔸 := 𝔸) w' ⊆ D) :
    EqAt ((alloc w).bind fun x => (write x w').map fun _ => x) (alloc w') D V p := by
  refine
    { left := SafeAt.proof_bind (proof_safeAt_act SEOpD16.alloc w hc (proof_std_alloc_ne p w))
        fun g m hj B x V' m' p' he hj' hc' _ => ?_
      right := proof_safeAt_act SEOpD16.alloc w' hc (proof_std_alloc_ne p w')
      erased := fun g m hj => ?_ }
  · obtain ⟨-, hm, -, -, -, t, ht, -, rfl⟩ := proof_alloc_ends.1 he
    have hg : x ∉ g.dom := fun hd => hm (by
      rw [mem_w1 _ _ _ hj]
      exact Finset.mem_union_right _ (FMap.dom_subset_supp g hd))
    exact (proof_safeAt_act SEOpD16.write (x, w') hc' (proof_std_write_ne (FMap.mem_dom_of_eq_some
      (proof_part_val hj' (wr_val_self m x t ht w V) hg)) w')).proof_map _
  · ext o
    constructor
    · rintro ⟨B, x, V', m', he, rfl⟩
      obtain ⟨rfl, hm, -, hV, hDx, t, ht, -, rfl, rfl⟩ := (proof_alloc_write_ends w w').1 he
      exact ⟨{x}, x, _, _, proof_alloc_ends.2
        ⟨rfl, hm, fun hx => hDx (hD' hx), hV, hDx, t, ht, rfl, rfl⟩, rfl⟩
    · rintro ⟨B, x, V', m', he, rfl⟩
      obtain ⟨rfl, hm, -, hV, hDx, t, ht, rfl, rfl⟩ := proof_alloc_ends.1 he
      refine ⟨{x}, x, V.set x (t + 1), wr m x (t + 1) (Nat.succ_pos _) w' V,
        (proof_alloc_write_ends w w').2 ⟨rfl, hm, fun hx => hDx (hD hx), hV, hDx, t + 1,
          Nat.succ_pos _, by omega, rfl, rfl⟩, ?_⟩
      rw [erase_wr, erase_wr]

theorem proof_alloc_free_ends {u : PUnit} (w : Val 𝔸) :
    ((alloc w).bind fun x => free x).ends D V m B u V' m' ↔
      ∃ x t, B = {x} ∧ x ∉ supp (𝔸 := 𝔸) m ∧ x ∉ supp (𝔸 := 𝔸) w ∧ x ∉ supp (𝔸 := 𝔸) V ∧ x ∉ D ∧
        0 < t ∧ V' = V.set x t ∧ m' = m := by
  constructor
  · rintro ⟨B₁, B₂, x, V₁, m₁, he₁, he₂, rfl⟩
    obtain ⟨rfl, hm, hw, hV, hD, t, ht, rfl, rfl⟩ := proof_alloc_ends.1 he₁
    obtain ⟨-, rfl, rfl, rfl⟩ := (proof_free_ends (wr_val_self m x t ht w V)).1 he₂
    exact ⟨x, t, Finset.union_empty _, hm, hw, hV, hD, ht, rfl, (proof_remove_wr m x t ht w V).trans
      (proof_remove_of_not_mem fun hd => hm (FMap.dom_subset_supp m hd))⟩
  · rintro ⟨x, t, rfl, hm, hw, hV, hD, ht, rfl, rfl⟩
    refine ⟨{x}, ∅, x, V.set x t, wr m' x t ht w V,
      proof_alloc_ends.2 ⟨rfl, hm, hw, hV, hD, t, ht, rfl, rfl⟩,
      (proof_free_ends (wr_val_self m' x t ht w V)).2 ⟨?_, rfl, rfl, ((proof_remove_wr m' x t ht w V).trans
        (proof_remove_of_not_mem fun hd => hm (FMap.dom_subset_supp m' hd))).symm⟩,
      (Finset.union_empty _).symm⟩
    rw [Hist.firstTs_one, RA.View.set_ts_self]

theorem proof_law_alloc_free (D : Finset 𝔸) {p : Mem 𝔸} (hc : Cur V p) (w : Val 𝔸) :
    EqAt ((alloc w).bind fun x => free x) (ret PUnit.unit) D V p := by
  refine
    { left := SafeAt.proof_bind (proof_safeAt_act SEOpD16.alloc w hc (proof_std_alloc_ne p w))
        fun g m hj B x V' m' p' he hj' hc' _ => ?_
      right := proof_safeAt_ret _ hc
      erased := fun g m hj => ?_ }
  · obtain ⟨-, hm, -, -, -, t, ht, -, rfl⟩ := proof_alloc_ends.1 he
    have hg : x ∉ g.dom := fun hd => hm (by
      rw [mem_w1 _ _ _ hj]
      exact Finset.mem_union_right _ (FMap.dom_subset_supp g hd))
    exact proof_safeAt_act SEOpD16.free x hc' (proof_std_free_ne (FMap.mem_dom_of_eq_some
      (proof_part_val hj' (wr_val_self m x t ht w V) hg)))
  · rw [Code.proof_erased_ret]
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) m ∪ (supp w ∪ supp V) ∪ D)
    simp only [Finset.mem_union, not_or] at hx
    refine proof_erased_eq_singleton ⟨{x}, PUnit.unit, V.set x 1, m, (proof_alloc_free_ends w).2
      ⟨x, 1, rfl, hx.1.1, hx.1.2.1, hx.1.2.2, hx.2, Nat.one_pos, rfl, rfl⟩⟩ ?_
    intro B u V' m' he
    obtain ⟨y, t, rfl, hm, -, -, -, -, -, rfl⟩ := (proof_alloc_free_ends w).1 he
    refine proof_mk_of_disjoint ?_
    rw [supp_prod, Std.supp_punit, Finset.empty_union]
    exact Finset.disjoint_singleton_left.2 fun hy => hm (supp_erase_subset m' hy)

theorem proof_alloc_free_view {u : PUnit} (w : Val 𝔸)
    (he : ((alloc w).bind fun x => free x).ends D V m B u V' m') : m' = m ∧ V' ≠ V := by
  obtain ⟨x, t, -, -, -, hV, -, ht, rfl, rfl⟩ := (proof_alloc_free_ends w).1 he
  refine ⟨rfl, fun e => ?_⟩
  have := congrArg (fun W : RA.View 𝔸 => W.ts x) e
  simp only [RA.View.set_ts_self, RA.View.ts_eq_zero hV] at this
  omega

theorem proof_safeAt_two {X : Type} {p₁ p₂ p : Mem 𝔸} (hc : Cur V p) (hp : Join p₁ p₂ p)
    (k₁ : (Std.asigD16 𝔸).Kind) (a₁ : (Std.asigD16 𝔸).Arg k₁) (k₂ : (Std.asigD16 𝔸).Kind)
    (a₂ : (Std.asigD16 𝔸).Arg k₂) (s₁ : (Std.machD16 𝔸).step ⟨k₁, a₁⟩ (erase p₁) ≠ none)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none)
    (f : (Std.asigD16 𝔸).Ret k₁ → (Std.asigD16 𝔸).Ret k₂ → X) :
    ((act k₁ a₁).bind fun x => (act k₂ a₂).map fun y => f x y).SafeAt D V p := by
  obtain ⟨hc₁, hc₂⟩ := (cur_join hp).1 hc
  refine SafeAt.proof_bind ((proof_safeAt_act k₁ a₁ hc₁ s₁).proof_frame hp hc₂)
    fun g m hj B x V' m' p' he hj' hc' hV => ?_
  obtain ⟨q, hq, hm⟩ := join_assoc hp hj
  obtain ⟨p₁', hj₁, -, -⟩ := act_cur k₁ a₁ hc₁ hm s₁ B x V' m' he.1
  obtain ⟨p'', hp'', hm''⟩ := join_unassoc hq hj₁
  obtain rfl := join_cancel hj' hm''
  exact ((proof_safeAt_act k₂ a₂ (hc₂.mono hV) s₂).proof_frame (join_comm hp'')
    ((cur_join hp'').1 hc').1).proof_map _

theorem proof_commute_sub (D : Finset 𝔸) {X : Type} [Nominal 𝔸 X] {p₁ p₂ p g : Mem 𝔸} (hc : Cur V p)
    (hp : Join p₁ p₂ p) (hj : Join p g m) {k₁ k₂ : (Std.asigD16 𝔸).Kind} (hk₁ : k₁ ≠ SEOpD16.alloc)
    (hk₂ : k₂ ≠ SEOpD16.alloc) (a₁ : (Std.asigD16 𝔸).Arg k₁) (a₂ : (Std.asigD16 𝔸).Arg k₂)
    (s₁ : (Std.machD16 𝔸).step ⟨k₁, a₁⟩ (erase p₁) ≠ none)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none)
    (f : (Std.asigD16 𝔸).Ret k₁ → (Std.asigD16 𝔸).Ret k₂ → X) :
    ((act k₁ a₁).bind fun x => (act k₂ a₂).map fun y => f x y).erased D V m ⊆
      ((act k₂ a₂).bind fun y => (act k₁ a₁).map fun x => f x y).erased D V m := by
  rintro o ⟨B, z, V₂, m₂, ⟨B₁, B₂, x, V₁, m₁, ⟨hs₁, -⟩, ⟨y, ⟨hs₂, -⟩, rfl⟩, rfl⟩, rfl⟩
  obtain rfl := proof_actStep_binder k₁ hk₁ a₁ V m B₁ x V₁ m₁ hs₁
  obtain rfl := proof_actStep_binder k₂ hk₂ a₂ V₁ m₁ B₂ y V₂ m₂ hs₂
  obtain ⟨hc₁, hc₂⟩ := (cur_join hp).1 hc
  -- the first step, with the part `p₁` beside `p₂ · g`
  obtain ⟨q₁, hq₁, hm⟩ := join_assoc hp hj
  obtain ⟨p₁', hj₁, -, -⟩ := act_cur k₁ a₁ hc₁ hm s₁ ∅ x V₁ m₁ hs₁
  have hV₁ := (act_erase k₁ a₁ V m ∅ x V₁ m₁ hs₁).2
  -- the second step, with the part `p₂` beside `g · p₁'`
  obtain ⟨r₁, hr₁, hm₁⟩ := join_assoc hq₁ (join_comm hj₁)
  obtain ⟨p₂', hj₂, -, -⟩ := act_cur k₂ a₂ (hc₂.mono hV₁) hm₁ s₂ ∅ y V₂ m₂ hs₂
  -- the second action first: at `V`, beside `p₁ · g`
  obtain ⟨r₀, hr₀, hm₀⟩ := join_assoc (join_comm hp) hj
  obtain ⟨W₁, p₂s, n₁, ht₂, hjn₁, -, hW₁, he₂⟩ := proof_transfer k₂ a₂ hc₂ s₂ hm₁ hs₂ hj₂ hm₀
  -- then the first: at the view after it, beside `g · p₂s`
  obtain ⟨u₁, hu₁, hn₁⟩ := join_assoc hr₀ (join_comm hjn₁)
  obtain ⟨W₂, p₁s, n₂, ht₁, hjn₂, -, -, he₁⟩ :=
    proof_transfer k₁ a₁ (hc₁.mono hW₁) s₁ hm hs₁ hj₁ hn₁
  have hu := erase_join hu₁
  have hn := erase_join hjn₂
  rw [he₂] at hu
  rw [he₁] at hn
  have hmm : erase n₂ = erase m₂ := proof_join_swap hu hn (erase_join hr₁) (erase_join hj₂)
  exact ⟨∅ ∪ ∅, f x y, W₂, n₂, ⟨∅, ∅, y, W₁, n₁, ⟨ht₂, Finset.disjoint_empty_left _⟩,
    ⟨x, ⟨ht₁, Finset.disjoint_empty_left _⟩, rfl⟩, rfl⟩, by rw [hmm]⟩

theorem proof_law_commute (D : Finset 𝔸) {p₁ p₂ p : Mem 𝔸} (hc : Cur V p) (hp : Join p₁ p₂ p)
    {k₁ k₂ : (Std.asigD16 𝔸).Kind} (hk₁ : k₁ ≠ SEOpD16.alloc) (hk₂ : k₂ ≠ SEOpD16.alloc)
    (a₁ : (Std.asigD16 𝔸).Arg k₁) (a₂ : (Std.asigD16 𝔸).Arg k₂)
    (s₁ : (Std.machD16 𝔸).step ⟨k₁, a₁⟩ (erase p₁) ≠ none)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none) :
    EqAt ((act k₁ a₁).bind fun x => (act k₂ a₂).map fun y => (x, y))
      ((act k₂ a₂).bind fun y => (act k₁ a₁).map fun x => (x, y)) D V p where
  left := proof_safeAt_two hc hp k₁ a₁ k₂ a₂ s₁ s₂ Prod.mk
  right := proof_safeAt_two hc (join_comm hp) k₂ a₂ k₁ a₁ s₂ s₁ fun y x => (x, y)
  erased := fun _ _ hj => Set.Subset.antisymm
    (proof_commute_sub D hc hp hj hk₁ hk₂ a₁ a₂ s₁ s₂ Prod.mk)
    (proof_commute_sub D hc (join_comm hp) hj hk₂ hk₁ a₂ a₁ s₂ s₁ fun y x => (x, y))

theorem proof_law_commute_write_write (D : Finset 𝔸) {p : Mem 𝔸} (hc : Cur V p) {l' : 𝔸}
    (hl : l ∈ p.dom) (hl' : l' ∈ p.dom) (hne : l ≠ l') (v v' : Val 𝔸) :
    EqAt ((write l v).bind fun x => (write l' v').map fun y => (x, y))
      ((write l' v').bind fun y => (write l v).map fun x => (x, y)) D V p := by
  obtain ⟨p₁, p₂, hp, h₁, h₂⟩ := proof_split_cells hl hl' hne
  exact proof_law_commute D hc hp (k₁ := SEOpD16.write) (k₂ := SEOpD16.write) (fun e => by cases e)
    (fun e => by cases e) (l, v) (l', v')
    (proof_std_write_ne h₁ v) (proof_std_write_ne h₂ v')

theorem proof_commute_read_ends {p₁ p₂ p g : Mem 𝔸} (hc : Cur V p) (hp : Join p₁ p₂ p) (hj : Join p g m)
    (e : p₁.val l = some ⟨h⟩) (k₂ : (Std.asigD16 𝔸).Kind) (a₂ : (Std.asigD16 𝔸).Arg k₂)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none) {z : Val 𝔸 × (Std.asigD16 𝔸).Ret k₂} :
    ((read l).bind fun x => (act k₂ a₂).map fun y => (x, y)).ends D V m B z V' m' ↔
      ((act k₂ a₂).bind fun y => (read l).map fun x => (x, y)).ends D V m B z V' m' := by
  obtain ⟨hc₁, hc₂⟩ := (cur_join hp).1 hc
  obtain ⟨q, hq, hm⟩ := join_assoc (join_comm hp) hj
  have eq : q.val l = some ⟨h⟩ := FMap.excl_join_val_left hq e
  have em : m.val l = some ⟨h⟩ := FMap.excl_join_val_right hm eq
  -- a step of the other action keeps the cell of `l`, and its view is current for the cell
  have key : ∀ {B₂ : Finset 𝔸} {y : (Std.asigD16 𝔸).Ret k₂} {V₂ : RA.View 𝔸} {m₂ : Mem 𝔸},
      (mach 𝔸).ActStep ⟨k₂, (a₂, V)⟩ m B₂ (y, V₂) m₂ →
        m₂.val l = some ⟨h⟩ ∧ h.lastTs ≤ V₂.ts l ∧ V₂ ⊔ h.lastVw = V₂ := by
    intro B₂ y V₂ m₂ hs
    obtain ⟨p₂', hj₂, -, -⟩ := act_cur k₂ a₂ hc₂ hm s₂ B₂ y V₂ m₂ hs
    have hV := (act_erase k₂ a₂ V m B₂ y V₂ m₂ hs).2
    exact ⟨FMap.excl_join_val_right hj₂ eq, (hc₁ l h e).2.trans (hV l),
      RA.View.sup_eq_left ((hc₁ l h e).1.trans hV)⟩
  constructor
  · rintro ⟨B₁, B₂, x, V₁, m₁, he₁, ⟨y, ⟨hs₂, hd₂⟩, rfl⟩, rfl⟩
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := (proof_read_ends em).1 he₁
    rw [RA.View.sup_eq_left (hc₁ l h e).1] at hs₂
    obtain ⟨e₂, h1, h2⟩ := key hs₂
    exact ⟨B₂, ∅, y, V', m',
      ⟨hs₂, Finset.disjoint_of_subset_right Finset.subset_union_left hd₂⟩,
      ⟨h.lastVal, (proof_read_ends e₂).2 ⟨h1, rfl, rfl, h2.symm, rfl⟩, rfl⟩,
      by rw [Finset.empty_union, Finset.union_empty]⟩
  · rintro ⟨B₂, B₁, y, V₁, m₁, ⟨hs₂, hd₂⟩, ⟨x, he₁, rfl⟩, rfl⟩
    obtain ⟨e₂, h1, h2⟩ := key hs₂
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := (proof_read_ends e₂).1 he₁
    have hdm : Disjoint B₂ (supp (𝔸 := 𝔸) m) := by
      obtain ⟨_, _, _, _, hd⟩ := hs₂
      exact hd
    rw [h2]
    refine ⟨∅, B₂, h.lastVal, V, m, (proof_read_ends em).2 ⟨(hc₁ l h e).2, rfl, rfl,
      (RA.View.sup_eq_left (hc₁ l h e).1).symm, rfl⟩, ⟨y, ⟨hs₂, ?_⟩, rfl⟩,
      by rw [Finset.empty_union, Finset.union_empty]⟩
    rw [Finset.disjoint_union_right]
    exact ⟨hd₂, Finset.disjoint_of_subset_right
      ((Hist.supp_lastVal_subset h).trans (supp_hist_subset em)) hdm⟩

theorem proof_law_commute_read (D : Finset 𝔸) {p₁ p₂ p : Mem 𝔸} (hc : Cur V p) (hp : Join p₁ p₂ p)
    (hl : l ∈ p₁.dom) (k₂ : (Std.asigD16 𝔸).Kind) (a₂ : (Std.asigD16 𝔸).Arg k₂)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none) :
    EqAt ((read l).bind fun x => (act k₂ a₂).map fun y => (x, y))
      ((act k₂ a₂).bind fun y => (read l).map fun x => (x, y)) D V p := by
  obtain ⟨h, e⟩ := exists_hist hl
  exact
    { left := proof_safeAt_two hc hp SEOpD16.read l k₂ a₂ (proof_std_read_ne hl) s₂ Prod.mk
      right := proof_safeAt_two hc (join_comm hp) k₂ a₂ SEOpD16.read l s₂ (proof_std_read_ne hl)
        fun y x => (x, y)
      erased := fun g m hj => proof_erased_congr fun B z V' m' =>
        proof_commute_read_ends hc hp hj e k₂ a₂ s₂ }

theorem proof_mk_smul_eq {Z : Type} [Nominal 𝔸 Z] (π : FinPerm 𝔸) (B : Finset 𝔸) (z : Z)
    (hπ : ∀ a ∈ supp (𝔸 := 𝔸) z, a ∉ B → π a = a) :
    Res.mk (B.map π.toEmbedding) (π • z) = Res.mk B z := by
  rw [← Res.smul_mk]
  exact smul_eq_of_fixes_supp fun a ha => by
    rw [Res.supp_mk, Finset.mem_sdiff] at ha
    exact hπ a ha.1 ha.2

theorem proof_res_new_cell {Y Z : Type} [Nominal 𝔸 Y] [Nominal 𝔸 Z] (f : 𝔸 → Y → Z)
    (hf : ∀ (π : FinPerm 𝔸) (x : 𝔸) (y : Y), π • f x y = f (π x) (π • y))
    (hfs : ∀ (x : 𝔸) (y : Y), supp (𝔸 := 𝔸) (f x y) ⊆ insert x (supp y)) (y : Y) (H : Heap 𝔸)
    (w : Val 𝔸) {x x' : 𝔸} (hx : x ∉ supp (𝔸 := 𝔸) y ∪ (supp H ∪ supp w))
    (hx' : x' ∉ supp (𝔸 := 𝔸) y ∪ (supp H ∪ supp w)) :
    Res.mk {x} (f x y, H.set x w) = Res.mk {x'} (f x' y, H.set x' w) := by
  have fix : ∀ a ∈ supp (𝔸 := 𝔸) y ∪ (supp H ∪ supp w), FinPerm.swap x x' a = a := fun a ha =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hx (e ▸ ha)) (fun e => hx' (e ▸ ha))
  have hy : FinPerm.swap x x' • y = y := smul_eq_of_fixes_supp fun a ha =>
    fix a (Finset.mem_union_left _ ha)
  have hH : FinPerm.swap x x' • H = H := smul_eq_of_fixes_supp fun a ha =>
    fix a (Finset.mem_union_right _ (Finset.mem_union_left _ ha))
  have hw : FinPerm.swap x x' • w = w := smul_eq_of_fixes_supp fun a ha =>
    fix a (Finset.mem_union_right _ (Finset.mem_union_right _ ha))
  have e : FinPerm.swap x x' • ((f x y, H.set x w) : Z × Heap 𝔸) = (f x' y, H.set x' w) := by
    show (FinPerm.swap x x' • f x y, FinPerm.swap x x' • H.set x w) = _
    rw [hf, Heap.smul_set, hy, hH, hw, FinPerm.swap_apply_left]
  have key := proof_mk_smul_eq (FinPerm.swap x x') {x} ((f x y, H.set x w) : Z × Heap 𝔸)
    (fun a ha hax => by
      refine fix a ?_
      rw [supp_prod] at ha
      rcases Finset.mem_union.1 ha with ha | ha
      · rcases Finset.mem_insert.1 (hfs x y ha) with ha | ha
        · exact (hax (Finset.mem_singleton.2 ha)).elim
        · exact Finset.mem_union_left _ ha
      · rcases Finset.mem_insert.1 (Heap.supp_set_subset H x w ha) with ha | ha
        · exact (hax (Finset.mem_singleton.2 ha)).elim
        · exact Finset.mem_union_right _ ha)
  rw [e, Finset.map_singleton, FinPerm.toEmbedding_apply, FinPerm.swap_apply_left] at key
  exact key.symm

theorem proof_res_two_cells {Z : Type} [Nominal 𝔸 Z] (f : 𝔸 → 𝔸 → Z)
    (hf : ∀ (π : FinPerm 𝔸) (x y : 𝔸), π • f x y = f (π x) (π y))
    (hfs : ∀ x y : 𝔸, supp (𝔸 := 𝔸) (f x y) ⊆ {x, y}) (H : Heap 𝔸) (w w' : Val 𝔸)
    {x y x' y' : 𝔸} (hx : x ∉ supp (𝔸 := 𝔸) H ∪ (supp w ∪ supp w'))
    (hy : y ∉ supp (𝔸 := 𝔸) H ∪ (supp w ∪ supp w'))
    (hx' : x' ∉ supp (𝔸 := 𝔸) H ∪ (supp w ∪ supp w'))
    (hy' : y' ∉ supp (𝔸 := 𝔸) H ∪ (supp w ∪ supp w')) (hxy : x ≠ y) (h3 : y' ≠ x)
    (hxy' : x' ≠ y') :
    Res.mk ({x} ∪ {y}) (f x y, (H.set x w).set y w') =
      Res.mk ({x'} ∪ {y'}) (f x' y', (H.set x' w).set y' w') := by
  obtain ⟨π, πx, πy, πfix⟩ : ∃ π : FinPerm 𝔸, π x = x' ∧ π y = y' ∧
      ∀ a, a ≠ x → a ≠ x' → a ≠ y → a ≠ y' → π a = a :=
    ⟨FinPerm.swap x x' * FinPerm.swap y y', by
      rw [FinPerm.mul_apply, FinPerm.swap_apply_of_ne_of_ne hxy h3.symm,
        FinPerm.swap_apply_left], by
      rw [FinPerm.mul_apply, FinPerm.swap_apply_left,
        FinPerm.swap_apply_of_ne_of_ne h3 hxy'.symm], fun a e1 e2 e3 e4 => by
      rw [FinPerm.mul_apply, FinPerm.swap_apply_of_ne_of_ne e3 e4,
        FinPerm.swap_apply_of_ne_of_ne e1 e2]⟩
  have fix : ∀ a ∈ supp (𝔸 := 𝔸) H ∪ (supp w ∪ supp w'), π a = a := fun a ha =>
    πfix a (fun e => hx (e ▸ ha)) (fun e => hx' (e ▸ ha)) (fun e => hy (e ▸ ha))
      (fun e => hy' (e ▸ ha))
  have hH : π • H = H := smul_eq_of_fixes_supp fun a ha => fix a (Finset.mem_union_left _ ha)
  have hw : π • w = w := smul_eq_of_fixes_supp fun a ha =>
    fix a (Finset.mem_union_right _ (Finset.mem_union_left _ ha))
  have hw' : π • w' = w' := smul_eq_of_fixes_supp fun a ha =>
    fix a (Finset.mem_union_right _ (Finset.mem_union_right _ ha))
  have e : π • ((f x y, (H.set x w).set y w') : Z × Heap 𝔸) =
      (f x' y', (H.set x' w).set y' w') := by
    show (π • f x y, π • (H.set x w).set y w') = _
    rw [hf, Heap.smul_set, Heap.smul_set, hH, hw, hw', πx, πy]
  have key := proof_mk_smul_eq π ({x} ∪ {y}) ((f x y, (H.set x w).set y w') : Z × Heap 𝔸)
    (fun a ha hax => by
      rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton, not_or] at hax
      refine fix a ?_
      rw [supp_prod] at ha
      rcases Finset.mem_union.1 ha with ha | ha
      · have := hfs x y ha
        rw [Finset.mem_insert, Finset.mem_singleton] at this
        exact (this.elim hax.1 hax.2).elim
      · rcases Finset.mem_insert.1 (Heap.supp_set_subset _ y w' ha) with ha | ha
        · exact (hax.2 ha).elim
        · rcases Finset.mem_union.1 ha with ha | ha
          · rcases Finset.mem_insert.1 (Heap.supp_set_subset H x w ha) with ha | ha
            · exact (hax.1 ha).elim
            · rcases Finset.mem_union.1 ha with ha | ha
              · exact Finset.mem_union_left _ ha
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ ha)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ ha))
  rw [e, Finset.map_union, Finset.map_singleton, Finset.map_singleton,
    FinPerm.toEmbedding_apply, FinPerm.toEmbedding_apply, πx, πy] at key
  exact key.symm

theorem proof_commute_alloc_sub {Z : Type} [Nominal 𝔸 Z] {p₁ p₂ p g : Mem 𝔸} (hc : Cur V p)
    (hp : Join p₁ p₂ p) (hj : Join p g m) (w : Val 𝔸) {k₂ : (Std.asigD16 𝔸).Kind}
    (hk₂ : k₂ ≠ SEOpD16.alloc) (a₂ : (Std.asigD16 𝔸).Arg k₂) (hDa : supp (𝔸 := 𝔸) a₂ ⊆ D)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none)
    (f : 𝔸 → (Std.asigD16 𝔸).Ret k₂ → Z) :
    ((alloc w).bind fun x => (act k₂ a₂).map fun y => f x y).erased D V m ⊆
      ((act k₂ a₂).bind fun y => (alloc w).map fun x => f x y).erased D V m := by
  rintro o ⟨B, z, V₂, m₂, ⟨B₁, B₂, x, V₁, m₁, he₁, ⟨y, ⟨hs₂, -⟩, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨rfl, hxm, hxw, hxV, hxD, t, ht, rfl, rfl⟩ := proof_alloc_ends.1 he₁
  obtain rfl := proof_actStep_binder k₂ hk₂ a₂ _ _ B₂ y V₂ m₂ hs₂
  obtain ⟨-, hc₂⟩ := (cur_join hp).1 hc
  obtain ⟨r, -, hm⟩ := join_assoc (join_comm hp) hj
  have hxp : x ∉ p₂.dom := fun hd => hxm (by
    rw [mem_w1 _ _ _ hm]
    exact Finset.mem_union_left _ (FMap.dom_subset_supp p₂ hd))
  have hm₁ : Join p₂ (wr r x t ht w V) (wr m x t ht w V) :=
    join_comm (join_wr (join_comm hm) hxp t ht w V)
  have hV₁ : V ≤ V.set x t := RA.View.le_set (by
    rw [RA.View.ts_eq_zero hxV]
    exact Nat.zero_le t)
  obtain ⟨p₂', hj₂, -, -⟩ := act_cur k₂ a₂ (hc₂.mono hV₁) hm₁ s₂ ∅ y V₂ m₂ hs₂
  -- the same step at `V`, from the memory without the new cell
  obtain ⟨W₁, p₂s, n₁, ht₂, hjn₁, -, -, he₂⟩ := proof_transfer k₂ a₂ hc₂ s₂ hm₁ hs₂ hj₂ hm
  have hsup : supp (𝔸 := 𝔸) (((y, W₁), n₁) : ((Std.asigD16 𝔸).Ret k₂ × RA.View 𝔸) × Mem 𝔸) ⊆
      (supp a₂ ∪ supp V) ∪ supp m := by
    obtain ⟨O, hstep, hmem, -, -⟩ := ht₂
    have h1 := noInvent (⟨k₂, (a₂, V)⟩ : (asig 𝔸).Act) m O hstep _ hmem
    rw [Res.supp_mk, Finset.sdiff_empty] at h1
    exact h1.trans (Finset.union_subset_union_left (Finset.subset_of_eq (supp_act k₂ a₂ V)))
  have hx : x ∉ supp (𝔸 := 𝔸) (((y, W₁), n₁) : ((Std.asigD16 𝔸).Ret k₂ × RA.View 𝔸) × Mem 𝔸) :=
    fun h => by
      rcases Finset.mem_union.1 (hsup h) with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact hxD (hDa h)
        · exact hxV h
      · exact hxm h
  rw [supp_prod, supp_prod] at hx
  simp only [Finset.mem_union, not_or] at hx
  obtain ⟨⟨hxy, hxW⟩, hxn⟩ := hx
  have hmm : erase m₂ = (erase n₁).set x w := by
    have j1 := erase_join hj₂
    rw [erase_wr, ← he₂] at j1
    have hxd : x ∉ (erase p₂s).dom := fun hd => hxn (by
      rw [mem_w1 _ _ _ hjn₁]
      exact Finset.mem_union_left _ (supp_erase_subset p₂s (Heap.dom_subset_supp _ hd)))
    exact join_func (join_comm j1) (Heap.join_set (join_comm (erase_join hjn₁)) hxd w)
  refine ⟨∅ ∪ {x}, f x y, W₁.set x 1, wr n₁ x 1 Nat.one_pos w W₁, ⟨∅, {x}, y, W₁, n₁,
    ⟨ht₂, Finset.disjoint_empty_left _⟩,
    ⟨x, proof_alloc_ends.2 ⟨rfl, hxn, hxw, hxW, ?_, 1, Nat.one_pos, rfl, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  · rw [Finset.mem_union, not_or]
    exact ⟨hxD, hxy⟩
  · rw [erase_wr, hmm, Finset.union_comm]

theorem proof_commute_alloc_sub' {Z : Type} [Nominal 𝔸 Z] {p₁ p₂ p g : Mem 𝔸} (hc : Cur V p)
    (hp : Join p₁ p₂ p) (hj : Join p g m) (w : Val 𝔸) {k₂ : (Std.asigD16 𝔸).Kind}
    (hk₂ : k₂ ≠ SEOpD16.alloc) (a₂ : (Std.asigD16 𝔸).Arg k₂)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none)
    (f : 𝔸 → (Std.asigD16 𝔸).Ret k₂ → Z)
    (hf : ∀ (π : FinPerm 𝔸) (x : 𝔸) (y : (Std.asigD16 𝔸).Ret k₂), π • f x y = f (π x) (π • y))
    (hfs : ∀ (x : 𝔸) (y : (Std.asigD16 𝔸).Ret k₂), supp (𝔸 := 𝔸) (f x y) ⊆ insert x (supp y)) :
    ((act k₂ a₂).bind fun y => (alloc w).map fun x => f x y).erased D V m ⊆
      ((alloc w).bind fun x => (act k₂ a₂).map fun y => f x y).erased D V m := by
  rintro o ⟨B, z, V₂, m₂, ⟨B₁, B₂, y, V₁, m₁, ⟨hs₂, -⟩, ⟨x, he₁, rfl⟩, rfl⟩, rfl⟩
  obtain rfl := proof_actStep_binder k₂ hk₂ a₂ V m B₁ y V₁ m₁ hs₂
  obtain ⟨rfl, hxm, hxw, -, hxD, t, ht, rfl, rfl⟩ := proof_alloc_ends.1 he₁
  rw [Finset.mem_union, not_or] at hxD
  obtain ⟨-, hc₂⟩ := (cur_join hp).1 hc
  obtain ⟨r, -, hm⟩ := join_assoc (join_comm hp) hj
  obtain ⟨p₂', hj₂, -, -⟩ := act_cur k₂ a₂ hc₂ hm s₂ ∅ y V₁ m₁ hs₂
  -- a name that is new to everything
  obtain ⟨x', hx'⟩ := Infinite.exists_notMem_finset
    (supp (𝔸 := 𝔸) m ∪ supp w ∪ supp V ∪ D ∪ supp m₁ ∪ supp y)
  simp only [Finset.mem_union, not_or] at hx'
  obtain ⟨⟨⟨⟨⟨hx'm, hx'w⟩, hx'V⟩, hx'D⟩, hx'm₁⟩, hx'y⟩ := hx'
  have hx'p : x' ∉ p₂.dom := fun hd => hx'm (by
    rw [mem_w1 _ _ _ hm]
    exact Finset.mem_union_left _ (FMap.dom_subset_supp p₂ hd))
  have hm₁ : Join p₂ (wr r x' 1 Nat.one_pos w V) (wr m x' 1 Nat.one_pos w V) :=
    join_comm (join_wr (join_comm hm) hx'p 1 Nat.one_pos w V)
  have hV' : V ≤ V.set x' 1 := RA.View.le_set (by
    rw [RA.View.ts_eq_zero hx'V]
    exact Nat.zero_le 1)
  -- the same step at the view after `alloc`, from the memory with the new cell
  obtain ⟨W, p₂s, n, htr, hjn, -, -, he⟩ :=
    proof_transfer k₂ a₂ (hc₂.mono hV') s₂ hm hs₂ hj₂ hm₁
  have hmm : erase n = (erase m₁).set x' w := by
    have j1 := erase_join hjn
    rw [erase_wr, he] at j1
    have hxd : x' ∉ (erase p₂').dom := fun hd => hx'm₁ (by
      rw [mem_w1 _ _ _ hj₂]
      exact Finset.mem_union_left _ (supp_erase_subset p₂' (Heap.dom_subset_supp _ hd)))
    exact join_func (join_comm j1) (Heap.join_set (join_comm (erase_join hj₂)) hxd w)
  refine ⟨{x'} ∪ ∅, f x' y, W, n, ⟨{x'}, ∅, x', V.set x' 1, wr m x' 1 Nat.one_pos w V,
    proof_alloc_ends.2 ⟨rfl, hx'm, hx'w, hx'V, hx'D, 1, Nat.one_pos, rfl, rfl⟩,
    ⟨y, ⟨htr, Finset.disjoint_empty_left _⟩, rfl⟩, rfl⟩, ?_⟩
  rw [erase_wr, hmm, Finset.empty_union, Finset.union_empty]
  refine proof_res_new_cell f hf hfs y (erase m₁) w ?_ ?_
  · simp only [Finset.mem_union, not_or]
    exact ⟨hxD.2, fun h => hxm (supp_erase_subset m₁ h), hxw⟩
  · simp only [Finset.mem_union, not_or]
    exact ⟨hx'y, fun h => hx'm₁ (supp_erase_subset m₁ h), hx'w⟩

theorem proof_commute_alloc_alloc_sub {Z : Type} [Nominal 𝔸 Z] (w w' : Val 𝔸)
    (hD : supp (𝔸 := 𝔸) w ⊆ D) (hD' : supp (𝔸 := 𝔸) w' ⊆ D) (f : 𝔸 → 𝔸 → Z)
    (hf : ∀ (π : FinPerm 𝔸) (x y : 𝔸), π • f x y = f (π x) (π y))
    (hfs : ∀ x y : 𝔸, supp (𝔸 := 𝔸) (f x y) ⊆ {x, y}) :
    ((alloc w).bind fun x => (alloc w').map fun y => f x y).erased D V m ⊆
      ((alloc w').bind fun y => (alloc w).map fun x => f x y).erased D V m := by
  rintro o ⟨B, z, V₂, m₂, ⟨B₁, B₂, x, V₁, m₁, he₁, ⟨y, he₂, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨rfl, hxm, hxw, hxV, hxD, t, ht, rfl, rfl⟩ := proof_alloc_ends.1 he₁
  obtain ⟨rfl, hym, hyw', -, hyD, t', ht', rfl, rfl⟩ := proof_alloc_ends.1 he₂
  rw [Finset.mem_union, not_or] at hyD
  have hyx : y ≠ x := fun e => hyD.2 (by
    rw [e]
    exact (Finset.subset_of_eq (supp_name x).symm) (Finset.mem_singleton_self x))
  have hxe : x ∉ supp (𝔸 := 𝔸) (erase m) := fun h => hxm (supp_erase_subset m h)
  have hye : y ∉ supp (𝔸 := 𝔸) (erase m) := fun h => hym (supp_erase_subset _ (by
    rw [erase_wr, Heap.supp_set_fresh (fun hd => hxe (Heap.dom_subset_supp _ hd))]
    exact Finset.mem_union_left _ h))
  -- two names that are new to everything
  obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset
    (supp (𝔸 := 𝔸) m ∪ supp w ∪ supp w' ∪ supp V ∪ D ∪ {x, y})
  obtain ⟨x', hx'⟩ := Infinite.exists_notMem_finset
    (supp (𝔸 := 𝔸) m ∪ supp w ∪ supp w' ∪ supp V ∪ D ∪ {x, y, y'})
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hy' hx'
  obtain ⟨⟨⟨⟨⟨hy'm, hy'w⟩, hy'w'⟩, hy'V⟩, hy'D⟩, hy'x, hy'y⟩ := hy'
  obtain ⟨⟨⟨⟨⟨hx'm, hx'w⟩, hx'w'⟩, hx'V⟩, hx'D⟩, hx'x, hx'y, hx'y'⟩ := hx'
  refine ⟨{y'} ∪ {x'}, f x' y', (V.set y' 1).set x' 1,
    wr (wr m y' 1 Nat.one_pos w' V) x' 1 Nat.one_pos w (V.set y' 1),
    ⟨{y'}, {x'}, y', V.set y' 1, wr m y' 1 Nat.one_pos w' V,
      proof_alloc_ends.2 ⟨rfl, hy'm, hy'w', hy'V, hy'D, 1, Nat.one_pos, rfl, rfl⟩,
      ⟨x', proof_alloc_ends.2 ⟨rfl, ?_, hx'w, ?_, ?_, 1, Nat.one_pos, rfl, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  · intro h
    have h' := supp_wr_subset m y' 1 Nat.one_pos w' V h
    simp only [Finset.mem_insert, Finset.mem_union] at h'
    rcases h' with h' | h' | h' | h'
    exacts [hx'y' h', hx'm h', hx'w' h', hx'V h']
  · intro h
    rcases Finset.mem_insert.1 (RA.View.supp_set_subset V y' 1 h) with h' | h'
    exacts [hx'y' h', hx'V h']
  · rw [Finset.mem_union, not_or]
    exact ⟨hx'D, fun h => hx'y' (Finset.mem_singleton.1
      ((Finset.subset_of_eq (supp_name y')) h))⟩
  · rw [erase_wr, erase_wr, erase_wr, erase_wr, Heap.set_comm (erase m) (Ne.symm hx'y') w' w,
      Finset.union_comm {y'} {x'}]
    refine proof_res_two_cells f hf hfs (erase m) w w' ?_ ?_ ?_ ?_ hyx.symm hy'x hx'y'
    · simp only [Finset.mem_union, not_or]
      exact ⟨hxe, hxw, fun h => hxD (hD' h)⟩
    · simp only [Finset.mem_union, not_or]
      exact ⟨hye, fun h => hyD.1 (hD h), hyw'⟩
    · simp only [Finset.mem_union, not_or]
      exact ⟨fun h => hx'm (supp_erase_subset m h), hx'w, hx'w'⟩
    · simp only [Finset.mem_union, not_or]
      exact ⟨fun h => hy'm (supp_erase_subset m h), hy'w, hy'w'⟩

theorem proof_commute_alloc_erased {Z : Type} [Nominal 𝔸 Z] {p₁ p₂ p g : Mem 𝔸} (hc : Cur V p)
    (hp : Join p₁ p₂ p) (hj : Join p g m) {w : Val 𝔸} (hDw : supp (𝔸 := 𝔸) w ⊆ D)
    (k₂ : (Std.asigD16 𝔸).Kind) (a₂ : (Std.asigD16 𝔸).Arg k₂) (hDa : supp (𝔸 := 𝔸) a₂ ⊆ D)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none)
    (f : 𝔸 → (Std.asigD16 𝔸).Ret k₂ → Z)
    (hf : ∀ (π : FinPerm 𝔸) (x : 𝔸) (y : (Std.asigD16 𝔸).Ret k₂), π • f x y = f (π x) (π • y))
    (hfs : ∀ (x : 𝔸) (y : (Std.asigD16 𝔸).Ret k₂), supp (𝔸 := 𝔸) (f x y) ⊆ insert x (supp y)) :
    ((alloc w).bind fun x => (act k₂ a₂).map fun y => f x y).erased D V m =
      ((act k₂ a₂).bind fun y => (alloc w).map fun x => f x y).erased D V m := by
  by_cases hk : k₂ = SEOpD16.alloc
  · subst hk
    have hfs' : ∀ x y : 𝔸, supp (𝔸 := 𝔸) (f x y) ⊆ {x, y} := fun x y =>
      (hfs x y).trans (Finset.insert_subset_insert x (Finset.subset_of_eq (supp_name y)))
    exact Set.Subset.antisymm (proof_commute_alloc_alloc_sub w a₂ hDw hDa f hf hfs')
      (proof_commute_alloc_alloc_sub a₂ w hDa hDw (fun y x => f x y) (fun π y x => hf π x y)
        fun y x => (hfs' x y).trans (Finset.subset_of_eq (Finset.pair_comm x y)))
  · exact Set.Subset.antisymm (proof_commute_alloc_sub hc hp hj w hk a₂ hDa s₂ f)
      (proof_commute_alloc_sub' hc hp hj w hk a₂ s₂ f hf hfs)

theorem proof_law_commute_alloc {p₁ p₂ p : Mem 𝔸} (hc : Cur V p) (hp : Join p₁ p₂ p) {w : Val 𝔸}
    (hDw : supp (𝔸 := 𝔸) w ⊆ D) (k₂ : (Std.asigD16 𝔸).Kind) (a₂ : (Std.asigD16 𝔸).Arg k₂)
    (hDa : supp (𝔸 := 𝔸) a₂ ⊆ D) (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none) :
    EqAt ((alloc w).bind fun x => (act k₂ a₂).map fun y => (x, y))
      ((act k₂ a₂).bind fun y => (alloc w).map fun x => (x, y)) D V p where
  left := proof_safeAt_two hc hp SEOpD16.alloc w k₂ a₂ (proof_std_alloc_ne p₁ w) s₂ Prod.mk
  right := proof_safeAt_two hc (join_comm hp) k₂ a₂ SEOpD16.alloc w s₂ (proof_std_alloc_ne p₁ w)
    fun y x => (x, y)
  erased := fun _ _ hj => proof_commute_alloc_erased hc hp hj hDw k₂ a₂ hDa s₂ Prod.mk
    (fun _ _ _ => rfl) fun x y => Finset.subset_of_eq (by
      rw [supp_prod, supp_name, Finset.insert_eq])

theorem proof_law_commute_alloc_right {p₁ p₂ p : Mem 𝔸} (hc : Cur V p) (hp : Join p₁ p₂ p)
    (k₁ : (Std.asigD16 𝔸).Kind) (a₁ : (Std.asigD16 𝔸).Arg k₁) (hDa : supp (𝔸 := 𝔸) a₁ ⊆ D)
    {w : Val 𝔸} (hDw : supp (𝔸 := 𝔸) w ⊆ D)
    (s₁ : (Std.machD16 𝔸).step ⟨k₁, a₁⟩ (erase p₁) ≠ none) :
    EqAt ((act k₁ a₁).bind fun x => (alloc w).map fun y => (x, y))
      ((alloc w).bind fun y => (act k₁ a₁).map fun x => (x, y)) D V p where
  left := proof_safeAt_two hc hp k₁ a₁ SEOpD16.alloc w s₁ (proof_std_alloc_ne p₂ w) Prod.mk
  right := proof_safeAt_two hc (join_comm hp) SEOpD16.alloc w k₁ a₁ (proof_std_alloc_ne p₂ w) s₁
    fun y x => (x, y)
  erased := fun _ _ hj => (proof_commute_alloc_erased hc (join_comm hp) hj hDw k₁ a₁ hDa s₁
    (fun y x => (x, y)) (fun _ _ _ => rfl) fun y x => Finset.subset_of_eq (by
      rw [supp_prod, supp_name, Finset.insert_eq, Finset.union_comm])).symm

theorem proof_law_commute_names {p₁ p₂ p : Mem 𝔸} (hc : Cur V p) (hp : Join p₁ p₂ p)
    (k₁ k₂ : (Std.asigD16 𝔸).Kind) (a₁ : (Std.asigD16 𝔸).Arg k₁) (a₂ : (Std.asigD16 𝔸).Arg k₂)
    (hD₁ : supp (𝔸 := 𝔸) a₁ ⊆ D) (hD₂ : supp (𝔸 := 𝔸) a₂ ⊆ D)
    (s₁ : (Std.machD16 𝔸).step ⟨k₁, a₁⟩ (erase p₁) ≠ none)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none) :
    EqAt ((act k₁ a₁).bind fun x => (act k₂ a₂).map fun y => (x, y))
      ((act k₂ a₂).bind fun y => (act k₁ a₁).map fun x => (x, y)) D V p := by
  by_cases hk₁ : k₁ = SEOpD16.alloc
  · subst hk₁
    exact proof_law_commute_alloc hc hp hD₁ k₂ a₂ hD₂ s₂
  by_cases hk₂ : k₂ = SEOpD16.alloc
  · subst hk₂
    exact proof_law_commute_alloc_right hc hp k₁ a₁ hD₁ hD₂ s₁
  · exact proof_law_commute D hc hp hk₁ hk₂ a₁ a₂ s₁ s₂

theorem proof_write_not_det (w : Val 𝔸) (e : m.val l = some ⟨h⟩) (hV : h.firstTs ≤ V.ts l) :
    ∃ O, (mach 𝔸).step ⟨SEOpD16.write, ((l, w), V)⟩ m = some O ∧ (∃ o ∈ O, ∃ o' ∈ O, o ≠ o') ∧
      (over 𝔸).eraseOut SEOpD16.write '' O = {Res.mk ∅ (PUnit.unit, (erase m).set l w)} := by
  have lt1 : V.ts l < max (V.ts l) h.lastTs + 1 := Nat.lt_succ_of_le (le_max_left _ _)
  have lt2 : h.lastTs < max (V.ts l) h.lastTs + 1 := Nat.lt_succ_of_le (le_max_right _ _)
  refine ⟨_, step_write e hV, ⟨Res.mk ∅ ((PUnit.unit, V.set l (max (V.ts l) h.lastTs + 1)),
      wr m l (max (V.ts l) h.lastTs + 1) (Nat.succ_pos _) w V),
    ⟨_, Nat.succ_pos _, lt1, lt2, rfl⟩,
    Res.mk ∅ ((PUnit.unit, V.set l (max (V.ts l) h.lastTs + 2)),
      wr m l (max (V.ts l) h.lastTs + 2) (Nat.succ_pos _) w V),
    ⟨_, Nat.succ_pos _, Nat.lt_succ_of_lt lt1, Nat.lt_succ_of_lt lt2, rfl⟩, fun heq => ?_⟩, ?_⟩
  · obtain ⟨e', -⟩ := Res.eq_of_mk_eq_mk_empty heq
    have := congrArg (fun y : (PUnit × RA.View 𝔸) × Mem 𝔸 => y.1.2.ts l) e'
    simp only [RA.View.set_ts_self] at this
    omega
  · have h1 := (over 𝔸).step_erase SEOpD16.write (l, w) V m (step_write e hV)
    have h2 := std_write (w := erase m) (FMap.mem_dom_of_eq_some e) w
    exact Option.some.inj (h1.symm.trans h2)

omit [Infinite 𝔸] in
theorem proof_cell_val (l : 𝔸) (t₀ : ℕ) (ht₀ : 0 < t₀) (v : Val 𝔸) :
    (cell l t₀ ht₀ v).val l =
      some ⟨Hist.one t₀ ht₀ (v, (RA.View.zero : RA.View 𝔸).set l t₀)⟩ :=
  FMap.val_single_self l _

omit [Infinite 𝔸] in
theorem proof_cur_cell (l : 𝔸) (t₀ : ℕ) (ht₀ : 0 < t₀) (v : Val 𝔸) :
    Cur ((RA.View.zero : RA.View 𝔸).set l t₀) (cell l t₀ ht₀ v) := fun a c e => by
  by_cases ha : a = l
  · subst ha
    rw [proof_cell_val] at e
    obtain rfl := Excl.mk.inj (Option.some.inj e)
    rw [Hist.lastVw_one, Hist.lastTs_one, RA.View.set_ts_self]
    exact ⟨le_rfl, le_rfl⟩
  · rw [cell, FMap.val_single_of_ne ha] at e
    cases e

theorem proof_write_write_sub {x : PUnit} (w w' : Val 𝔸)
    (he : ((write l w).bind fun _ => write l w').ends D V m B x V' m') :
    (write l w').ends D V m B x V' m' := by
  obtain ⟨B₁, B₂, u, V₁, m₁, he₁, -, -⟩ := id he
  obtain ⟨h, e⟩ := proof_write_hist he₁
  obtain ⟨hV, rfl, t, ht, h1, h2, rfl, rfl⟩ := (proof_write_write_ends e w w').1 he
  exact (proof_write_ends e).2 ⟨hV, rfl, t, ht, by omega, by omega, rfl, rfl⟩

theorem proof_write_write_strict (D : Finset 𝔸) (w w' : Val 𝔸) (e : m.val l = some ⟨h⟩)
    (hV : h.firstTs ≤ V.ts l) :
    ∃ V' m', (write l w').ends D V m ∅ PUnit.unit V' m' ∧
      ¬ ((write l w).bind fun _ => write l w').ends D V m ∅ PUnit.unit V' m' := by
  refine ⟨_, _, proof_write_end D w' e hV (Nat.succ_pos _)
    (Nat.lt_succ_of_le (le_max_left (V.ts l) h.lastTs))
    (Nat.lt_succ_of_le (le_max_right (V.ts l) h.lastTs)), fun he => ?_⟩
  obtain ⟨-, -, t, ht, h1, h2, hVt, -⟩ := (proof_write_write_ends e w w').1 he
  have := congrArg (fun W : RA.View 𝔸 => W.ts l) hVt
  simp only [RA.View.set_ts_self] at this
  omega

theorem proof_write_write_example (l : 𝔸) (v w w' : Val 𝔸) (t₀ : ℕ) (ht₀ : 0 < t₀) :
    Cur ((RA.View.zero : RA.View 𝔸).set l t₀) (cell l t₀ ht₀ v) ∧
      (write l w').ends ∅ ((RA.View.zero : RA.View 𝔸).set l t₀) (cell l t₀ ht₀ v) ∅ PUnit.unit
        (((RA.View.zero : RA.View 𝔸).set l t₀).set l (t₀ + 1))
        (wr (cell l t₀ ht₀ v) l (t₀ + 1) (Nat.succ_pos _) w'
          ((RA.View.zero : RA.View 𝔸).set l t₀)) ∧
      ¬ ((write l w).bind fun _ => write l w').ends ∅ ((RA.View.zero : RA.View 𝔸).set l t₀)
        (cell l t₀ ht₀ v) ∅ PUnit.unit (((RA.View.zero : RA.View 𝔸).set l t₀).set l (t₀ + 1))
        (wr (cell l t₀ ht₀ v) l (t₀ + 1) (Nat.succ_pos _) w'
          ((RA.View.zero : RA.View 𝔸).set l t₀)) := by
  have hf : (Hist.one t₀ ht₀ (v, (RA.View.zero : RA.View 𝔸).set l t₀)).firstTs ≤
      ((RA.View.zero : RA.View 𝔸).set l t₀).ts l := by
    rw [Hist.firstTs_one, RA.View.set_ts_self]
  refine ⟨proof_cur_cell l t₀ ht₀ v, proof_write_end ∅ w' (proof_cell_val l t₀ ht₀ v) hf (Nat.succ_pos _) ?_ ?_,
    fun he => ?_⟩
  · rw [RA.View.set_ts_self]
    exact Nat.lt_succ_self _
  · rw [Hist.lastTs_one]
    exact Nat.lt_succ_self _
  · obtain ⟨-, -, t, ht, h1, -, hVt, -⟩ := (proof_write_write_ends (proof_cell_val l t₀ ht₀ v) w w').1 he
    have := congrArg (fun W : RA.View 𝔸 => W.ts l) hVt
    simp only [RA.View.set_ts_self] at this h1
    omega

theorem proof_commute_writes_ne {l' : 𝔸} (hne : l ≠ l') (v v' : Val 𝔸) {D' B' : Finset 𝔸}
    {x x' : PUnit × PUnit} {V₁ V₂ : RA.View 𝔸} {m₁ m₂ : Mem 𝔸}
    (h₁ : ((write l v).bind fun x => (write l' v').map fun y => (x, y)).ends D V m B x V₁ m₁)
    (h₂ : ((write l' v').bind fun y => (write l v).map fun x => (x, y)).ends D' V m B' x' V₂ m₂) :
    m₁ ≠ m₂ := by
  obtain ⟨B₁, B₂, u, W, n, he₁, ⟨u', he₂, -⟩, -⟩ := h₁
  obtain ⟨B₁', B₂', y, W', n', he₁', ⟨y', he₂', -⟩, -⟩ := h₂
  obtain ⟨h, e⟩ := proof_write_hist he₁
  obtain ⟨-, -, t₁, ht₁, h1, -, rfl, rfl⟩ := (proof_write_ends e).1 he₁
  obtain ⟨k, ek⟩ := proof_write_hist he₂
  obtain ⟨-, -, t₂, ht₂, -, -, -, rfl⟩ := (proof_write_ends ek).1 he₂
  obtain ⟨h', e'⟩ := proof_write_hist he₁'
  obtain ⟨-, -, s₂, hs₂, -, -, rfl, rfl⟩ := (proof_write_ends e').1 he₁'
  obtain ⟨k', ek'⟩ := proof_write_hist he₂'
  obtain ⟨-, -, s₁, hs₁, -, -, -, rfl⟩ := (proof_write_ends ek').1 he₂'
  intro heq
  have h3 : (wr (wr m l t₁ ht₁ v V) l' t₂ ht₂ v' (V.set l t₁)).val l' =
      (wr (wr m l' s₂ hs₂ v' V) l s₁ hs₁ v (V.set l' s₂)).val l' := by rw [heq]
  rw [wr_val_self, wr_val_of_ne _ hne.symm, wr_val_self] at h3
  have h4 := congrArg (fun c : Hist 𝔸 => c.lastVw.ts l) (Excl.mk.inj (Option.some.inj h3))
  simp only [Hist.lastVw_one, RA.View.set_ts_ne _ _ hne, RA.View.set_ts_self] at h4
  omega

theorem proof_commute_writes_ends (D : Finset 𝔸) {l' : 𝔸} {h' : Hist 𝔸} (hne : l ≠ l')
    (e : m.val l = some ⟨h⟩) (e' : m.val l' = some ⟨h'⟩) (hV : h.firstTs ≤ V.ts l)
    (hV' : h'.firstTs ≤ V.ts l') (v v' : Val 𝔸) :
    ∃ (V₁ V₂ : RA.View 𝔸) (m₁ m₂ : Mem 𝔸),
      ((write l v).bind fun x => (write l' v').map fun y => (x, y)).ends D V m ∅
        (PUnit.unit, PUnit.unit) V₁ m₁ ∧
      ((write l' v').bind fun y => (write l v).map fun x => (x, y)).ends D V m ∅
        (PUnit.unit, PUnit.unit) V₂ m₂ ∧ m₁ ≠ m₂ ∧ erase m₁ = erase m₂ := by
  have ht : 0 < max (V.ts l) h.lastTs + 1 := Nat.succ_pos _
  have ht' : 0 < max (V.ts l') h'.lastTs + 1 := Nat.succ_pos _
  have a1 : V.ts l < max (V.ts l) h.lastTs + 1 := Nat.lt_succ_of_le (le_max_left _ _)
  have a2 : h.lastTs < max (V.ts l) h.lastTs + 1 := Nat.lt_succ_of_le (le_max_right _ _)
  have b1 : V.ts l' < max (V.ts l') h'.lastTs + 1 := Nat.lt_succ_of_le (le_max_left _ _)
  have b2 : h'.lastTs < max (V.ts l') h'.lastTs + 1 := Nat.lt_succ_of_le (le_max_right _ _)
  have hL : ((write l v).bind fun x => (write l' v').map fun y => (x, y)).ends D V m ∅
      (PUnit.unit, PUnit.unit) ((V.set l (max (V.ts l) h.lastTs + 1)).set l'
        (max (V.ts l') h'.lastTs + 1))
      (wr (wr m l (max (V.ts l) h.lastTs + 1) ht v V) l' (max (V.ts l') h'.lastTs + 1) ht' v'
        (V.set l (max (V.ts l) h.lastTs + 1))) := by
    refine ⟨∅, ∅, PUnit.unit, _, _, proof_write_end D v e hV ht a1 a2, ⟨PUnit.unit, proof_write_end _ v'
      ((wr_val_of_ne m hne.symm _ ht v V).trans e') ?_ ht' ?_ b2, rfl⟩,
      (Finset.union_empty _).symm⟩
    · rw [RA.View.set_ts_ne _ _ hne.symm]
      exact hV'
    · rw [RA.View.set_ts_ne _ _ hne.symm]
      exact b1
  have hR : ((write l' v').bind fun y => (write l v).map fun x => (x, y)).ends D V m ∅
      (PUnit.unit, PUnit.unit) ((V.set l' (max (V.ts l') h'.lastTs + 1)).set l
        (max (V.ts l) h.lastTs + 1))
      (wr (wr m l' (max (V.ts l') h'.lastTs + 1) ht' v' V) l (max (V.ts l) h.lastTs + 1) ht v
        (V.set l' (max (V.ts l') h'.lastTs + 1))) := by
    refine ⟨∅, ∅, PUnit.unit, _, _, proof_write_end D v' e' hV' ht' b1 b2, ⟨PUnit.unit, proof_write_end _ v
      ((wr_val_of_ne m hne _ ht' v' V).trans e) ?_ ht ?_ a2, rfl⟩,
      (Finset.union_empty _).symm⟩
    · rw [RA.View.set_ts_ne _ _ hne]
      exact hV
    · rw [RA.View.set_ts_ne _ _ hne]
      exact a1
  refine ⟨_, _, _, _, hL, hR, proof_commute_writes_ne hne v v' hL hR, ?_⟩
  rw [erase_wr, erase_wr, erase_wr, erase_wr, Heap.set_comm _ hne]

theorem proof_commute_writes_example {l' : 𝔸} (hne : l ≠ l') (v₀ v v' : Val 𝔸) :
    Cur (((RA.View.zero : RA.View 𝔸).set l 1).set l' 1) (cells2 l l' v₀) ∧
      ∃ (V₁ V₂ : RA.View 𝔸) (m₁ m₂ : Mem 𝔸),
        ((write l v).bind fun x => (write l' v').map fun y => (x, y)).ends ∅
          (((RA.View.zero : RA.View 𝔸).set l 1).set l' 1) (cells2 l l' v₀) ∅
          (PUnit.unit, PUnit.unit) V₁ m₁ ∧
        ((write l' v').bind fun y => (write l v).map fun x => (x, y)).ends ∅
          (((RA.View.zero : RA.View 𝔸).set l 1).set l' 1) (cells2 l l' v₀) ∅
          (PUnit.unit, PUnit.unit) V₂ m₂ ∧ m₁ ≠ m₂ ∧ erase m₁ = erase m₂ := by
  have e : (cells2 l l' v₀).val l = some ⟨Hist.one 1 Nat.one_pos
      (v₀, ((RA.View.zero : RA.View 𝔸).set l 1).set l' 1)⟩ := by
    rw [cells2, FMap.val_insert_of_ne _ hne]
    exact FMap.val_single_self l _
  have e' : (cells2 l l' v₀).val l' = some ⟨Hist.one 1 Nat.one_pos
      (v₀, ((RA.View.zero : RA.View 𝔸).set l 1).set l' 1)⟩ :=
    FMap.val_insert_self _ _ _
  have t1 : (((RA.View.zero : RA.View 𝔸).set l 1).set l' 1).ts l = 1 := by
    rw [RA.View.set_ts_ne _ _ hne, RA.View.set_ts_self]
  have t2 : (((RA.View.zero : RA.View 𝔸).set l 1).set l' 1).ts l' = 1 := RA.View.set_ts_self _ _ _
  refine ⟨fun a c ea => ?_, proof_commute_writes_ends ∅ hne e e' ?_ ?_ v v'⟩
  · by_cases ha' : a = l'
    · subst ha'
      rw [e'] at ea
      obtain rfl := Excl.mk.inj (Option.some.inj ea)
      rw [Hist.lastVw_one, Hist.lastTs_one, t2]
      exact ⟨le_rfl, le_rfl⟩
    · by_cases ha : a = l
      · subst ha
        rw [e] at ea
        obtain rfl := Excl.mk.inj (Option.some.inj ea)
        rw [Hist.lastVw_one, Hist.lastTs_one, t1]
        exact ⟨le_rfl, le_rfl⟩
      · rw [cells2, FMap.val_insert_of_ne _ ha', FMap.val_single_of_ne ha] at ea
        cases ea
  · rw [Hist.firstTs_one, t1]
  · rw [Hist.firstTs_one, t2]

theorem proof_alloc_write_strict (D : Finset 𝔸) (V : RA.View 𝔸) (m : Mem 𝔸) (w w' : Val 𝔸) :
    ∃ B x V' m', (alloc w').ends D V m B x V' m' ∧
      ¬ ((alloc w).bind fun x => (write x w').map fun _ => x).ends D V m B x V' m' := by
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) m ∪ (supp w' ∪ supp V) ∪ D)
  simp only [Finset.mem_union, not_or] at hx
  refine ⟨{x}, x, V.set x 1, wr m x 1 Nat.one_pos w' V, proof_alloc_ends.2
    ⟨rfl, hx.1.1, hx.1.2.1, hx.1.2.2, hx.2, 1, Nat.one_pos, rfl, rfl⟩, fun he => ?_⟩
  obtain ⟨-, -, -, -, -, t, ht, h2, hVt, -⟩ := (proof_alloc_write_ends w w').1 he
  have := congrArg (fun W : RA.View 𝔸 => W.ts x) hVt
  simp only [RA.View.set_ts_self] at this
  omega

theorem proof_alloc_write_example (D : Finset 𝔸) (V : RA.View 𝔸) (m : Mem 𝔸) (w w' : Val 𝔸) :
    (∃ x V' m', (alloc w').ends D V m {x} x V' m' ∧
        m'.val x = some ⟨Hist.one 1 Nat.one_pos (w', V')⟩) ∧
      ∀ B x V' m', ((alloc w).bind fun x => (write x w').map fun _ => x).ends D V m B x V' m' →
        ∃ t, ∃ ht : 0 < t, 2 ≤ t ∧ m'.val x = some ⟨Hist.one t ht (w', V')⟩ := by
  constructor
  · obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) m ∪ (supp w' ∪ supp V) ∪ D)
    simp only [Finset.mem_union, not_or] at hx
    exact ⟨x, V.set x 1, wr m x 1 Nat.one_pos w' V, proof_alloc_ends.2
      ⟨rfl, hx.1.1, hx.1.2.1, hx.1.2.2, hx.2, 1, Nat.one_pos, rfl, rfl⟩, wr_val_self _ _ _ _ _ _⟩
  · intro B x V' m' he
    obtain ⟨-, -, -, -, -, t, ht, h2, rfl, rfl⟩ := (proof_alloc_write_ends w w').1 he
    exact ⟨t, ht, h2, wr_val_self _ _ _ _ _ _⟩

theorem proof_alloc_write_names (V : RA.View 𝔸) (m : Mem 𝔸) (w : Val 𝔸) {a : 𝔸}
    (hm : a ∉ supp (𝔸 := 𝔸) m) (hw : a ∉ supp (𝔸 := 𝔸) w) (hV : a ∉ supp (𝔸 := 𝔸) V) :
    ((alloc w).bind fun x => (write x (Val.name a)).map fun _ => x).erased ∅ V m ≠
      (alloc (Val.name a)).erased ∅ V m := by
  intro heq
  have hmem : Res.mk {a} (a, erase (wr m a 2 (Nat.succ_pos _) (Val.name a) V)) ∈
      ((alloc w).bind fun x => (write x (Val.name a)).map fun _ => x).erased ∅ V m :=
    ⟨{a}, a, _, _, (proof_alloc_write_ends w (Val.name a)).2
      ⟨rfl, hm, hw, hV, Finset.notMem_empty a, 2, Nat.succ_pos _, le_rfl, rfl, rfl⟩, rfl⟩
  rw [heq] at hmem
  obtain ⟨B, x, V', m', he, e⟩ := hmem
  obtain ⟨rfl, -, hxa, -, -, t, ht, -, rfl⟩ := proof_alloc_ends.1 he
  rw [Val.supp_name, Finset.mem_singleton] at hxa
  rw [erase_wr, erase_wr] at e
  obtain ⟨π, hπ, -⟩ := Res.mk_eq_mk.1 e
  have h1 : π a = x := congrArg Prod.fst hπ
  have h2 : π • (erase m).set a (Val.name a) = (erase m).set x (Val.name a) :=
    congrArg Prod.snd hπ
  rw [Heap.smul_set, h1] at h2
  have h3 : ((π • erase m).set x (π • Val.name a)).val x =
      ((erase m).set x (Val.name a)).val x := by rw [h2]
  rw [Heap.set_val, Heap.set_val, RA.ifp rfl, RA.ifp rfl] at h3
  have h4 : Val.name (π a) = Val.name a := Option.some.inj h3
  rw [h1] at h4
  exact hxa (Val.name.inj h4)

theorem proof_read_view_example' {l' : 𝔸} (hne : l' ≠ l) (v : Val 𝔸) :
    ¬ Cur ((RA.View.zero : RA.View 𝔸).set l 1) (FMap.single l ⟨Hist.one 1 Nat.one_pos
        (v, ((RA.View.zero : RA.View 𝔸).set l 1).set l' 7)⟩) ∧
      ∃ V' : RA.View 𝔸, V' ≠ (RA.View.zero : RA.View 𝔸).set l 1 ∧
        (read l).ends ∅ ((RA.View.zero : RA.View 𝔸).set l 1)
          (FMap.single l ⟨Hist.one 1 Nat.one_pos
            (v, ((RA.View.zero : RA.View 𝔸).set l 1).set l' 7)⟩) ∅ v V'
          (FMap.single l ⟨Hist.one 1 Nat.one_pos
            (v, ((RA.View.zero : RA.View 𝔸).set l 1).set l' 7)⟩) := by
  have e : (FMap.single l (⟨Hist.one 1 Nat.one_pos
      (v, ((RA.View.zero : RA.View 𝔸).set l 1).set l' 7)⟩ : Excl (Hist 𝔸))).val l = some _ :=
    FMap.val_single_self l _
  constructor
  · intro hc
    have := (hc l _ e).1 l'
    rw [Hist.lastVw_one, RA.View.set_ts_self, RA.View.set_ts_ne _ _ hne, RA.View.zero_ts] at this
    omega
  · refine ⟨_, fun hV => ?_, (proof_read_ends e).2 ⟨?_, rfl, (Hist.lastVal_one _ _ _ _).symm, rfl, rfl⟩⟩
    · have := congrArg (fun W : RA.View 𝔸 => W.ts l') hV
      simp only [RA.View.sup_ts, Hist.lastVw_one, RA.View.set_ts_self,
        RA.View.set_ts_ne _ _ hne, RA.View.zero_ts] at this
      omega
    · rw [Hist.lastTs_one, RA.View.set_ts_self]

end RAV

end SSA
