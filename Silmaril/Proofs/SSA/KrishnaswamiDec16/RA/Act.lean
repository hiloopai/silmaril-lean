module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Act.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Act.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
theorem proof_smul_wr (π : FinPerm 𝔸) (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸)
    (V : RA.View 𝔸) : π • wr m l t ht v V = wr (π • m) (π l) t ht (π • v) (π • V) := by
  unfold wr
  rw [FMap.smul_insert, Excl.smul_mk, Hist.smul_one]
  show _ = (π • m).insert (π l) ⟨Hist.one t ht (π • v, (π • V).set (π l) t)⟩
  rw [← RA.View.smul_set]
  rfl

theorem proof_supp_wr_subset (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸) (V : RA.View 𝔸) :
    supp (𝔸 := 𝔸) (wr m l t ht v V) ⊆ insert l (supp m ∪ (supp v ∪ supp V)) := fun x hx => by
  have h1 := FMap.supp_insert_subset m l (⟨Hist.one t ht (v, V.set l t)⟩ : Excl (Hist 𝔸)) hx
  rw [Excl.supp_mk, Hist.supp_one, supp_prod] at h1
  simp only [Finset.mem_insert, Finset.mem_union] at h1 ⊢
  rcases h1 with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · have := RA.View.supp_set_subset V l t h
    rw [Finset.mem_insert] at this
    exact this.imp id fun h => Or.inr (Or.inr h)

theorem proof_supp_subset_wr (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸) (V : RA.View 𝔸) :
    supp (𝔸 := 𝔸) v ∪ supp V ⊆ insert l (supp (wr m l t ht v V)) := fun x hx => by
  have hc : supp (𝔸 := 𝔸) (v, V.set l t) ⊆ supp (wr m l t ht v V) := by
    rw [← Hist.supp_one t ht, ← Excl.supp_mk]
    exact FMap.supp_val_subset (wr_val_self m l t ht v V)
  rw [supp_prod] at hc
  rcases Finset.mem_union.1 hx with h | h
  · exact Finset.mem_insert_of_mem (hc (Finset.mem_union_left _ h))
  · have := RA.View.supp_subset_set V l t h
    rw [Finset.mem_insert] at this ⊢
    exact this.imp id fun h => hc (Finset.mem_union_right _ h)

theorem proof_join_wr {h g w : Mem 𝔸} (hj : Join h g w) {l : 𝔸} (hl : l ∉ g.dom) (t : ℕ) (ht : 0 < t)
    (v : Val 𝔸) (V : RA.View 𝔸) : Join (wr h l t ht v V) g (wr w l t ht v V) :=
  FMap.join_insert_of_not_mem hj hl _

theorem proof_step_read {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩)
    (hV : h.lastTs ≤ V.ts l) :
    (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m =
      some ({Res.mk ∅ ((h.lastVal, V ⊔ h.lastVw), m)} :
        Set (Res 𝔸 ((Val 𝔸 × RA.View 𝔸) × Mem 𝔸))) := by
  show (m.val l).bind _ = _
  rw [e]
  exact RA.ifn (Nat.not_lt.2 hV)

theorem proof_step_read_none {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} (e : m.val l = none) :
    (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m = none := by
  show (m.val l).bind _ = _
  rw [e]
  rfl

theorem proof_step_read_race {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩)
    (hV : V.ts l < h.lastTs) : (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m = none := by
  show (m.val l).bind _ = _
  rw [e]
  exact RA.ifp hV

theorem proof_step_write {l : 𝔸} {v : Val 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸}
    (e : m.val l = some ⟨h⟩) (hV : h.firstTs ≤ V.ts l) :
    (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m =
      some ({o | ∃ t, ∃ ht : 0 < t, V.ts l < t ∧ h.lastTs < t ∧
        o = Res.mk ∅ ((PUnit.unit, V.set l t), wr m l t ht v V)} :
        Set (Res 𝔸 ((PUnit × RA.View 𝔸) × Mem 𝔸))) := by
  show (m.val l).bind _ = _
  rw [e]
  exact RA.ifn (Nat.not_lt.2 hV)

theorem proof_step_write_none {l : 𝔸} {v : Val 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} (e : m.val l = none) :
    (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m = none := by
  show (m.val l).bind _ = _
  rw [e]
  rfl

theorem proof_step_write_race {l : 𝔸} {v : Val 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸}
    (e : m.val l = some ⟨h⟩) (hV : V.ts l < h.firstTs) :
    (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m = none := by
  show (m.val l).bind _ = _
  rw [e]
  exact RA.ifp hV

theorem proof_step_alloc (v : Val 𝔸) (V : RA.View 𝔸) (m : Mem 𝔸) :
    (mach 𝔸).step ⟨SEOpD16.alloc, (v, V)⟩ m =
      some ({o | ∃ l t, ∃ ht : 0 < t, l ∉ supp (𝔸 := 𝔸) m ∧ l ∉ supp (𝔸 := 𝔸) v ∧
        l ∉ supp (𝔸 := 𝔸) V ∧ o = Res.mk {l} ((l, V.set l t), wr m l t ht v V)} :
        Set (Res 𝔸 ((𝔸 × RA.View 𝔸) × Mem 𝔸))) :=
  rfl

theorem proof_step_free {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩)
    (hV : h.firstTs ≤ V.ts l) :
    (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m =
      some ({Res.mk ∅ ((PUnit.unit, V), FMap.erase m l)} :
        Set (Res 𝔸 ((PUnit × RA.View 𝔸) × Mem 𝔸))) := by
  show (m.val l).bind _ = _
  rw [e]
  exact RA.ifn (Nat.not_lt.2 hV)

theorem proof_step_free_none {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} (e : m.val l = none) :
    (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m = none := by
  show (m.val l).bind _ = _
  rw [e]
  rfl

theorem proof_step_free_race {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩)
    (hV : V.ts l < h.firstTs) : (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m = none := by
  show (m.val l).bind _ = _
  rw [e]
  exact RA.ifp hV

theorem proof_step_flip (u : PUnit) (V : RA.View 𝔸) (m : Mem 𝔸) :
    (mach 𝔸).step ⟨SEOpD16.flip, (u, V)⟩ m =
      some ({o | o = Res.mk ∅ ((Sum.inl PUnit.unit, V), m) ∨
        o = Res.mk ∅ ((Sum.inr PUnit.unit, V), m)} :
        Set (Res 𝔸 (((PUnit ⊕ PUnit) × RA.View 𝔸) × Mem 𝔸))) :=
  rfl

theorem proof_read_ne_none {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸}
    (h0 : (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m ≠ none) :
    ∃ h, m.val l = some ⟨h⟩ ∧ h.lastTs ≤ V.ts l := by
  cases e : m.val l with
  | none => exact (h0 (proof_step_read_none e)).elim
  | some c =>
    refine ⟨c.val, rfl, ?_⟩
    by_contra hV
    exact h0 (proof_step_read_race (h := c.val) e (Nat.not_le.1 hV))

theorem proof_write_ne_none {l : 𝔸} {v : Val 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸}
    (h0 : (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m ≠ none) :
    ∃ h, m.val l = some ⟨h⟩ ∧ h.firstTs ≤ V.ts l := by
  cases e : m.val l with
  | none => exact (h0 (proof_step_write_none e)).elim
  | some c =>
    refine ⟨c.val, rfl, ?_⟩
    by_contra hV
    exact h0 (proof_step_write_race (h := c.val) e (Nat.not_le.1 hV))

theorem proof_free_ne_none {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸}
    (h0 : (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m ≠ none) :
    ∃ h, m.val l = some ⟨h⟩ ∧ h.firstTs ≤ V.ts l := by
  cases e : m.val l with
  | none => exact (h0 (proof_step_free_none e)).elim
  | some c =>
    refine ⟨c.val, rfl, ?_⟩
    by_contra hV
    exact h0 (proof_step_free_race (h := c.val) e (Nat.not_le.1 hV))

theorem proof_read_mem {l : 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {h : Hist 𝔸} {B : Finset 𝔸} {b : Val 𝔸}
    {O : Set (Res 𝔸 ((Val 𝔸 × RA.View 𝔸) × Mem 𝔸))} (e : m.val l = some ⟨h⟩)
    (hstep : (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m = some O) (hmem : Res.mk B ((b, V'), m') ∈ O)
    (hsub : B ⊆ supp ((b, V'), m')) :
    h.lastTs ≤ V.ts l ∧ B = ∅ ∧ b = h.lastVal ∧ V' = V ⊔ h.lastVw ∧ m' = m := by
  obtain ⟨h₁, e₁, hV⟩ := proof_read_ne_none (by rw [hstep]; exact Option.some_ne_none O)
  obtain rfl : h₁ = h := Excl.mk.inj (Option.some.inj (e₁.symm.trans e))
  rw [proof_step_read e hV] at hstep
  obtain rfl := Option.some.inj hstep
  obtain ⟨e', rfl⟩ := res_eq_empty (Set.mem_singleton_iff.1 hmem) hsub
  obtain ⟨e'', rfl⟩ := Prod.mk.inj e'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e''
  exact ⟨hV, rfl, rfl, rfl, rfl⟩

theorem proof_write_mem {l : 𝔸} {v : Val 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {h : Hist 𝔸} {B : Finset 𝔸}
    {b : PUnit} {O : Set (Res 𝔸 ((PUnit × RA.View 𝔸) × Mem 𝔸))} (e : m.val l = some ⟨h⟩)
    (hstep : (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m = some O)
    (hmem : Res.mk B ((b, V'), m') ∈ O) (hsub : B ⊆ supp ((b, V'), m')) :
    h.firstTs ≤ V.ts l ∧ B = ∅ ∧ ∃ t, ∃ ht : 0 < t, V.ts l < t ∧ h.lastTs < t ∧ V' = V.set l t ∧
      m' = wr m l t ht v V := by
  obtain ⟨h₁, e₁, hV⟩ := proof_write_ne_none (by rw [hstep]; exact Option.some_ne_none O)
  obtain rfl : h₁ = h := Excl.mk.inj (Option.some.inj (e₁.symm.trans e))
  rw [proof_step_write e hV] at hstep
  obtain rfl := Option.some.inj hstep
  obtain ⟨t, ht, h1, h2, heq⟩ := hmem
  obtain ⟨e', rfl⟩ := res_eq_empty heq hsub
  obtain ⟨e'', rfl⟩ := Prod.mk.inj e'
  obtain ⟨-, rfl⟩ := Prod.mk.inj e''
  exact ⟨hV, rfl, t, ht, h1, h2, rfl, rfl⟩

theorem proof_alloc_mem {v : Val 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {B : Finset 𝔸} {b : 𝔸}
    {O : Set (Res 𝔸 ((𝔸 × RA.View 𝔸) × Mem 𝔸))}
    (hstep : (mach 𝔸).step ⟨SEOpD16.alloc, (v, V)⟩ m = some O) (hmem : Res.mk B ((b, V'), m') ∈ O)
    (hsub : B ⊆ supp ((b, V'), m')) :
    B = {b} ∧ b ∉ supp (𝔸 := 𝔸) m ∧ b ∉ supp (𝔸 := 𝔸) v ∧ b ∉ supp (𝔸 := 𝔸) V ∧
      ∃ t, ∃ ht : 0 < t, V' = V.set b t ∧ m' = wr m b t ht v V := by
  rw [proof_step_alloc] at hstep
  obtain rfl := Option.some.inj hstep
  obtain ⟨l, t, ht, hlm, hlv, hlV, e⟩ := hmem
  obtain ⟨π, hπ, hfix⟩ := Res.mk_eq_mk.1 e.symm
  have hπ' : π • (((l, V.set l t), wr m l t ht v V) : (𝔸 × RA.View 𝔸) × Mem 𝔸) = ((b, V'), m') := hπ
  have hb' : π l = b := congrArg (fun y => y.1.1) hπ'
  have hV' : π • V.set l t = V' := congrArg (fun y => y.1.2) hπ'
  have hm' : π • wr m l t ht v V = m' := congrArg (fun y => y.2) hπ'
  have hsx : supp (𝔸 := 𝔸) (((l, V.set l t), wr m l t ht v V) : (𝔸 × RA.View 𝔸) × Mem 𝔸) =
      ({l} ∪ supp (V.set l t)) ∪ supp (wr m l t ht v V) := by
    rw [supp_prod, supp_prod, supp_name]
  have hl : l ∈ supp (𝔸 := 𝔸) (((l, V.set l t), wr m l t ht v V) : (𝔸 × RA.View 𝔸) × Mem 𝔸) := by
    rw [hsx]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self l))
  have hsup : ∀ a, a ∈ supp (𝔸 := 𝔸) m ∪ (supp v ∪ supp V) → a ≠ l ∧
      a ∈ supp (𝔸 := 𝔸) (((l, V.set l t), wr m l t ht v V) : (𝔸 × RA.View 𝔸) × Mem 𝔸) := by
    intro a ha
    have hne : a ≠ l := by
      rintro rfl
      rcases Finset.mem_union.1 ha with h | h
      · exact hlm h
      · exact (Finset.mem_union.1 h).elim hlv hlV
    refine ⟨hne, ?_⟩
    rw [hsx]
    refine Finset.mem_union_right _ ?_
    rcases Finset.mem_union.1 ha with h | h
    · exact FMap.supp_subset_insert (fun hd => hlm (FMap.dom_subset_supp m hd)) _ h
    · exact (Finset.mem_insert.1 (proof_supp_subset_wr m l t ht v V h)).resolve_left hne
  have hfixa : ∀ a ∈ supp (𝔸 := 𝔸) m ∪ (supp v ∪ supp V), π a = a := fun a ha =>
    (hfix a (hsup a ha).2).1 fun hin => (hsup a ha).1 (Finset.mem_singleton.1 hin)
  have hm : π • m = m := smul_eq_of_fixes_supp fun a ha => hfixa a (Finset.mem_union_left _ ha)
  have hv : π • v = v := smul_eq_of_fixes_supp fun a ha =>
    hfixa a (Finset.mem_union_right _ (Finset.mem_union_left _ ha))
  have hV : π • V = V := smul_eq_of_fixes_supp fun a ha =>
    hfixa a (Finset.mem_union_right _ (Finset.mem_union_right _ ha))
  have hnew : ∀ a ∈ supp (𝔸 := 𝔸) m ∪ (supp v ∪ supp V), π l ≠ a := fun a ha e =>
    (hsup a ha).1 (π.injective ((hfixa a ha).trans e.symm))
  have hbB : π l ∈ B := ((hfix l hl).2).1 (Finset.mem_singleton_self l)
  subst hb'
  refine ⟨?_, fun h => hnew _ (Finset.mem_union_left _ h) rfl,
    fun h => hnew _ (Finset.mem_union_right _ (Finset.mem_union_left _ h)) rfl,
    fun h => hnew _ (Finset.mem_union_right _ (Finset.mem_union_right _ h)) rfl, t, ht, ?_, ?_⟩
  · refine Finset.Subset.antisymm (fun a ha => ?_) (Finset.singleton_subset_iff.2 hbB)
    have h1 := hsub ha
    rw [← hπ', mem_supp_smul] at h1
    have h2 := ((hfix _ h1).2).2 (by rw [FinPerm.apply_inv_self]; exact ha)
    rw [Finset.mem_singleton] at h2 ⊢
    rw [← h2, FinPerm.apply_inv_self]
  · rw [← hV', RA.View.smul_set, hV]
  · rw [← hm', proof_smul_wr, hm, hv, hV]

theorem proof_free_mem {l : 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {h : Hist 𝔸} {B : Finset 𝔸} {b : PUnit}
    {O : Set (Res 𝔸 ((PUnit × RA.View 𝔸) × Mem 𝔸))} (e : m.val l = some ⟨h⟩)
    (hstep : (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m = some O) (hmem : Res.mk B ((b, V'), m') ∈ O)
    (hsub : B ⊆ supp ((b, V'), m')) :
    h.firstTs ≤ V.ts l ∧ B = ∅ ∧ V' = V ∧ m' = FMap.erase m l := by
  obtain ⟨h₁, e₁, hV⟩ := proof_free_ne_none (by rw [hstep]; exact Option.some_ne_none O)
  obtain rfl : h₁ = h := Excl.mk.inj (Option.some.inj (e₁.symm.trans e))
  rw [proof_step_free e hV] at hstep
  obtain rfl := Option.some.inj hstep
  obtain ⟨e', rfl⟩ := res_eq_empty (Set.mem_singleton_iff.1 hmem) hsub
  obtain ⟨e'', rfl⟩ := Prod.mk.inj e'
  obtain ⟨-, rfl⟩ := Prod.mk.inj e''
  exact ⟨hV, rfl, rfl, rfl⟩

theorem proof_flip_mem {u : PUnit} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {B : Finset 𝔸} {b : PUnit ⊕ PUnit}
    {O : Set (Res 𝔸 (((PUnit ⊕ PUnit) × RA.View 𝔸) × Mem 𝔸))}
    (hstep : (mach 𝔸).step ⟨SEOpD16.flip, (u, V)⟩ m = some O) (hmem : Res.mk B ((b, V'), m') ∈ O)
    (hsub : B ⊆ supp ((b, V'), m')) : B = ∅ ∧ V' = V ∧ m' = m := by
  rw [proof_step_flip] at hstep
  obtain rfl := Option.some.inj hstep
  rcases hmem with heq | heq <;>
  · obtain ⟨e', rfl⟩ := res_eq_empty heq hsub
    obtain ⟨e'', rfl⟩ := Prod.mk.inj e'
    obtain ⟨-, rfl⟩ := Prod.mk.inj e''
    exact ⟨rfl, rfl, rfl⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_smul_val_none {π : FinPerm 𝔸} {m : Mem 𝔸} {l : 𝔸} (e : m.val l = none) :
    (π • m).val (π l) = none := by
  rw [FMap.smul_val, FinPerm.inv_apply_self, e]
  rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_smul_val_some {π : FinPerm 𝔸} {m : Mem 𝔸} {l : 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩) :
    (π • m).val (π l) = some ⟨π • h⟩ := by
  rw [FMap.smul_val, FinPerm.inv_apply_self, e]
  rfl

theorem proof_smul_out_wr (π : FinPerm 𝔸) (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸)
    (V : RA.View 𝔸) :
    π • (Res.mk ∅ ((PUnit.unit, V.set l t), wr m l t ht v V) :
        Res 𝔸 ((PUnit × RA.View 𝔸) × Mem 𝔸)) =
      Res.mk ∅ ((PUnit.unit, (π • V).set (π l) t), wr (π • m) (π l) t ht (π • v) (π • V)) := by
  rw [Res.smul_mk, Finset.map_empty]
  show Res.mk ∅ ((PUnit.unit, π • V.set l t), π • wr m l t ht v V) = _
  rw [RA.View.smul_set, proof_smul_wr]

theorem proof_smul_out_alloc (π : FinPerm 𝔸) (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸)
    (V : RA.View 𝔸) :
    π • (Res.mk {l} ((l, V.set l t), wr m l t ht v V) : Res 𝔸 ((𝔸 × RA.View 𝔸) × Mem 𝔸)) =
      Res.mk {π l} ((π l, (π • V).set (π l) t), wr (π • m) (π l) t ht (π • v) (π • V)) := by
  rw [Res.smul_mk, Finset.map_singleton, FinPerm.toEmbedding_apply]
  show Res.mk {π l} ((π l, π • V.set l t), π • wr m l t ht v V) = _
  rw [RA.View.smul_set, proof_smul_wr]

theorem proof_equivariant : (mach 𝔸).Equivariant := by
  rintro π ⟨k, arg⟩ m
  cases k with
  | read =>
    obtain ⟨l, V⟩ : 𝔸 × RA.View 𝔸 := arg
    show (mach 𝔸).step ⟨SEOpD16.read, (π l, π • V)⟩ (π • m) =
      ((mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m).map fun O => (fun x => π • x) '' O
    cases e : m.val l with
    | none =>
      rw [proof_step_read_none e, proof_step_read_none (proof_smul_val_none e)]
      rfl
    | some c =>
      have e' := proof_smul_val_some (π := π) (h := c.val) e
      by_cases hV : c.val.lastTs ≤ V.ts l
      · rw [proof_step_read (h := c.val) e hV, proof_step_read e'
          (by rw [Hist.lastTs_smul, RA.View.smul_ts_apply]; exact hV)]
        show some ({Res.mk ∅ (((π • c.val).lastVal, π • V ⊔ (π • c.val).lastVw), π • m)} :
            Set (Res 𝔸 ((Val 𝔸 × RA.View 𝔸) × Mem 𝔸))) =
          some ((fun x => π • x) '' ({Res.mk ∅ ((c.val.lastVal, V ⊔ c.val.lastVw), m)} :
            Set (Res 𝔸 ((Val 𝔸 × RA.View 𝔸) × Mem 𝔸))))
        rw [Set.image_singleton, Hist.lastVal_smul, Hist.lastVw_smul]
        rfl
      · rw [proof_step_read_race (h := c.val) e (Nat.not_le.1 hV), proof_step_read_race e'
          (by rw [Hist.lastTs_smul, RA.View.smul_ts_apply]; exact Nat.not_le.1 hV)]
        rfl
  | write =>
    obtain ⟨⟨l, v⟩, V⟩ : (𝔸 × Val 𝔸) × RA.View 𝔸 := arg
    show (mach 𝔸).step ⟨SEOpD16.write, ((π l, π • v), π • V)⟩ (π • m) =
      ((mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m).map fun O => (fun x => π • x) '' O
    cases e : m.val l with
    | none =>
      rw [proof_step_write_none e, proof_step_write_none (proof_smul_val_none e)]
      rfl
    | some c =>
      have e' := proof_smul_val_some (π := π) (h := c.val) e
      by_cases hV : c.val.firstTs ≤ V.ts l
      · rw [proof_step_write (h := c.val) e hV, proof_step_write e'
          (by rw [Hist.firstTs_smul, RA.View.smul_ts_apply]; exact hV)]
        show some _ = some _
        congr 1
        ext o
        constructor
        · rintro ⟨t, ht, h1, h2, rfl⟩
          rw [RA.View.smul_ts_apply] at h1
          rw [Hist.lastTs_smul] at h2
          exact ⟨_, ⟨t, ht, h1, h2, rfl⟩, proof_smul_out_wr π m l t ht v V⟩
        · rintro ⟨_, ⟨t, ht, h1, h2, rfl⟩, rfl⟩
          refine ⟨t, ht, ?_, ?_, proof_smul_out_wr π m l t ht v V⟩
          · rw [RA.View.smul_ts_apply]
            exact h1
          · rw [Hist.lastTs_smul]
            exact h2
      · rw [proof_step_write_race (h := c.val) e (Nat.not_le.1 hV), proof_step_write_race e'
          (by rw [Hist.firstTs_smul, RA.View.smul_ts_apply]; exact Nat.not_le.1 hV)]
        rfl
  | alloc =>
    obtain ⟨v, V⟩ : Val 𝔸 × RA.View 𝔸 := arg
    show (mach 𝔸).step ⟨SEOpD16.alloc, (π • v, π • V)⟩ (π • m) =
      ((mach 𝔸).step ⟨SEOpD16.alloc, (v, V)⟩ m).map fun O => (fun x => π • x) '' O
    rw [proof_step_alloc, proof_step_alloc]
    show some _ = some _
    congr 1
    ext o
    constructor
    · rintro ⟨l', t, ht, hm, hv, hV, rfl⟩
      rw [mem_supp_smul] at hm hv hV
      refine ⟨_, ⟨π⁻¹ l', t, ht, hm, hv, hV, rfl⟩, ?_⟩
      have := proof_smul_out_alloc π m (π⁻¹ l') t ht v V
      rw [FinPerm.apply_inv_self] at this
      exact this
    · rintro ⟨_, ⟨l, t, ht, hm, hv, hV, rfl⟩, rfl⟩
      refine ⟨π l, t, ht, ?_, ?_, ?_, proof_smul_out_alloc π m l t ht v V⟩
      · rw [mem_supp_smul, FinPerm.inv_apply_self]
        exact hm
      · rw [mem_supp_smul, FinPerm.inv_apply_self]
        exact hv
      · rw [mem_supp_smul, FinPerm.inv_apply_self]
        exact hV
  | free =>
    obtain ⟨l, V⟩ : 𝔸 × RA.View 𝔸 := arg
    show (mach 𝔸).step ⟨SEOpD16.free, (π l, π • V)⟩ (π • m) =
      ((mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m).map fun O => (fun x => π • x) '' O
    cases e : m.val l with
    | none =>
      rw [proof_step_free_none e, proof_step_free_none (proof_smul_val_none e)]
      rfl
    | some c =>
      have e' := proof_smul_val_some (π := π) (h := c.val) e
      by_cases hV : c.val.firstTs ≤ V.ts l
      · rw [proof_step_free (h := c.val) e hV, proof_step_free e'
          (by rw [Hist.firstTs_smul, RA.View.smul_ts_apply]; exact hV)]
        show some ({Res.mk ∅ ((PUnit.unit, π • V), FMap.erase (π • m) (π l))} :
            Set (Res 𝔸 ((PUnit × RA.View 𝔸) × Mem 𝔸))) =
          some ((fun x => π • x) '' ({Res.mk ∅ ((PUnit.unit, V), FMap.erase m l)} :
            Set (Res 𝔸 ((PUnit × RA.View 𝔸) × Mem 𝔸))))
        rw [Set.image_singleton, ← FMap.smul_erase]
        rfl
      · rw [proof_step_free_race (h := c.val) e (Nat.not_le.1 hV), proof_step_free_race e'
          (by rw [Hist.firstTs_smul, RA.View.smul_ts_apply]; exact Nat.not_le.1 hV)]
        rfl
  | flip =>
    obtain ⟨u, V⟩ : PUnit × RA.View 𝔸 := arg
    show (mach 𝔸).step ⟨SEOpD16.flip, (u, π • V)⟩ (π • m) =
      ((mach 𝔸).step ⟨SEOpD16.flip, (u, V)⟩ m).map fun O => (fun x => π • x) '' O
    rw [proof_step_flip, proof_step_flip]
    show some _ = some _
    congr 1
    ext o
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr rfl, rfl⟩
    · rintro ⟨_, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem proof_noInvent : (mach 𝔸).NoInvent := by
  rintro ⟨k, arg⟩ m
  rw [ActSig.supp_act]
  cases k with
  | read =>
    obtain ⟨l, V⟩ : 𝔸 × RA.View 𝔸 := arg
    intro O hstep o ho
    change (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m = some O at hstep
    obtain ⟨h, e, hV⟩ := proof_read_ne_none (by rw [hstep]; exact Option.some_ne_none O)
    rw [proof_step_read e hV] at hstep
    obtain rfl := Option.some.inj hstep
    obtain rfl := Set.mem_singleton_iff.1 ho
    show supp (𝔸 := 𝔸) (Res.mk (𝔸 := 𝔸) ∅
      (((h.lastVal, V ⊔ h.lastVw), m) : (Val 𝔸 × RA.View 𝔸) × Mem 𝔸)) ⊆
        supp ((l, V) : 𝔸 × RA.View 𝔸) ∪ supp m
    intro x hx
    simp only [Res.supp_mk, Finset.sdiff_empty, supp_prod, Finset.mem_union] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inr (supp_hist_subset e (Hist.supp_lastVal_subset h hx))
    · rcases Finset.mem_union.1 (RA.View.supp_sup_subset _ _ hx) with hx | hx
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (supp_hist_subset e (Hist.supp_lastVw_subset h hx))
    · exact Or.inr hx
  | write =>
    obtain ⟨⟨l, v⟩, V⟩ : (𝔸 × Val 𝔸) × RA.View 𝔸 := arg
    intro O hstep o ho
    change (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m = some O at hstep
    obtain ⟨h, e, hV⟩ := proof_write_ne_none (by rw [hstep]; exact Option.some_ne_none O)
    rw [proof_step_write e hV] at hstep
    obtain rfl := Option.some.inj hstep
    obtain ⟨t, ht, -, -, rfl⟩ := ho
    show supp (𝔸 := 𝔸) (Res.mk (𝔸 := 𝔸) ∅
      (((PUnit.unit, V.set l t), wr m l t ht v V) : (PUnit × RA.View 𝔸) × Mem 𝔸)) ⊆
        supp (((l, v), V) : (𝔸 × Val 𝔸) × RA.View 𝔸) ∪ supp m
    intro x hx
    simp only [Res.supp_mk, Finset.sdiff_empty, supp_prod, Finset.mem_union, supp_name,
      Finset.mem_singleton] at hx ⊢
    rcases hx with (hx | hx) | hx
    · rw [Std.supp_punit] at hx
      cases hx
    · have := RA.View.supp_set_subset V l t hx
      simp only [Finset.mem_insert] at this
      tauto
    · have := proof_supp_wr_subset m l t ht v V hx
      simp only [Finset.mem_union, Finset.mem_insert] at this
      tauto
  | alloc =>
    obtain ⟨v, V⟩ : Val 𝔸 × RA.View 𝔸 := arg
    intro O hstep o ho
    change (mach 𝔸).step ⟨SEOpD16.alloc, (v, V)⟩ m = some O at hstep
    rw [proof_step_alloc] at hstep
    obtain rfl := Option.some.inj hstep
    obtain ⟨l, t, ht, -, -, -, rfl⟩ := ho
    show supp (𝔸 := 𝔸) (Res.mk (𝔸 := 𝔸) {l}
      (((l, V.set l t), wr m l t ht v V) : (𝔸 × RA.View 𝔸) × Mem 𝔸)) ⊆
        supp ((v, V) : Val 𝔸 × RA.View 𝔸) ∪ supp m
    intro x hx
    simp only [Res.supp_mk, Finset.mem_sdiff, supp_prod, Finset.mem_union, supp_name,
      Finset.mem_singleton] at hx ⊢
    obtain ⟨hx, hne⟩ := hx
    rcases hx with (hx | hx) | hx
    · exact (hne hx).elim
    · have := RA.View.supp_set_subset V l t hx
      simp only [Finset.mem_insert] at this
      tauto
    · have := proof_supp_wr_subset m l t ht v V hx
      simp only [Finset.mem_union, Finset.mem_insert] at this
      tauto
  | free =>
    obtain ⟨l, V⟩ : 𝔸 × RA.View 𝔸 := arg
    intro O hstep o ho
    change (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m = some O at hstep
    obtain ⟨h, e, hV⟩ := proof_free_ne_none (by rw [hstep]; exact Option.some_ne_none O)
    rw [proof_step_free e hV] at hstep
    obtain rfl := Option.some.inj hstep
    obtain rfl := Set.mem_singleton_iff.1 ho
    show supp (𝔸 := 𝔸) (Res.mk (𝔸 := 𝔸) ∅
      (((PUnit.unit, V), FMap.erase m l) : (PUnit × RA.View 𝔸) × Mem 𝔸)) ⊆
        supp ((l, V) : 𝔸 × RA.View 𝔸) ∪ supp m
    intro x hx
    simp only [Res.supp_mk, Finset.sdiff_empty, supp_prod, Finset.mem_union] at hx ⊢
    rcases hx with (hx | hx) | hx
    · rw [Std.supp_punit] at hx
      cases hx
    · exact Or.inl (Or.inr hx)
    · exact Or.inr (FMap.supp_erase_subset m l hx)
  | flip =>
    obtain ⟨u, V⟩ : PUnit × RA.View 𝔸 := arg
    intro O hstep o ho
    change (mach 𝔸).step ⟨SEOpD16.flip, (u, V)⟩ m = some O at hstep
    rw [proof_step_flip] at hstep
    obtain rfl := Option.some.inj hstep
    rcases ho with rfl | rfl <;>
    · show supp (𝔸 := 𝔸) (Res.mk (𝔸 := 𝔸) ∅
        (((_, V), m) : ((PUnit ⊕ PUnit) × RA.View 𝔸) × Mem 𝔸)) ⊆
          supp ((u, V) : PUnit × RA.View 𝔸) ∪ supp m
      intro x hx
      simp only [Res.supp_mk, Finset.sdiff_empty, supp_prod, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · rw [Std.supp_choice] at hx
        cases hx
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx

theorem proof_not_blocked (a : (asig 𝔸).Act) (m : Mem 𝔸) : (mach 𝔸).step a m ≠ some ∅ := by
  obtain ⟨k, arg⟩ := a
  intro hb
  have h0 : (mach 𝔸).step ⟨k, arg⟩ m ≠ none := by
    rw [hb]
    exact Option.some_ne_none _
  cases k with
  | read =>
    obtain ⟨l, V⟩ : 𝔸 × RA.View 𝔸 := arg
    change (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m = some ∅ at hb
    obtain ⟨h, e, hV⟩ := proof_read_ne_none h0
    rw [proof_step_read e hV] at hb
    exact Set.singleton_ne_empty _ (Option.some.inj hb)
  | write =>
    obtain ⟨⟨l, v⟩, V⟩ : (𝔸 × Val 𝔸) × RA.View 𝔸 := arg
    change (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m = some ∅ at hb
    obtain ⟨h, e, hV⟩ := proof_write_ne_none h0
    rw [proof_step_write e hV] at hb
    have hm : (Res.mk ∅ ((PUnit.unit, V.set l (max (V.ts l) h.lastTs + 1)),
        wr m l (max (V.ts l) h.lastTs + 1) (Nat.succ_pos _) v V) :
        Res 𝔸 ((PUnit × RA.View 𝔸) × Mem 𝔸)) ∈
        {o | ∃ t, ∃ ht : 0 < t, V.ts l < t ∧ h.lastTs < t ∧
          o = Res.mk ∅ ((PUnit.unit, V.set l t), wr m l t ht v V)} :=
      ⟨_, Nat.succ_pos _, Nat.lt_succ_of_le (le_max_left _ _),
        Nat.lt_succ_of_le (le_max_right _ _), rfl⟩
    rw [Option.some.inj hb] at hm
    exact hm
  | alloc =>
    obtain ⟨v, V⟩ : Val 𝔸 × RA.View 𝔸 := arg
    change (mach 𝔸).step ⟨SEOpD16.alloc, (v, V)⟩ m = some ∅ at hb
    rw [proof_step_alloc] at hb
    obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) m ∪ (supp v ∪ supp V))
    simp only [Finset.mem_union, not_or] at hl
    have hm : (Res.mk {l} ((l, V.set l 1), wr m l 1 Nat.one_pos v V) :
        Res 𝔸 ((𝔸 × RA.View 𝔸) × Mem 𝔸)) ∈
        {o | ∃ l t, ∃ ht : 0 < t, l ∉ supp (𝔸 := 𝔸) m ∧ l ∉ supp (𝔸 := 𝔸) v ∧
          l ∉ supp (𝔸 := 𝔸) V ∧ o = Res.mk {l} ((l, V.set l t), wr m l t ht v V)} :=
      ⟨l, 1, Nat.one_pos, hl.1, hl.2.1, hl.2.2, rfl⟩
    rw [Option.some.inj hb] at hm
    exact hm
  | free =>
    obtain ⟨l, V⟩ : 𝔸 × RA.View 𝔸 := arg
    change (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m = some ∅ at hb
    obtain ⟨h, e, hV⟩ := proof_free_ne_none h0
    rw [proof_step_free e hV] at hb
    exact Set.singleton_ne_empty _ (Option.some.inj hb)
  | flip =>
    obtain ⟨u, V⟩ : PUnit × RA.View 𝔸 := arg
    change (mach 𝔸).step ⟨SEOpD16.flip, (u, V)⟩ m = some ∅ at hb
    rw [proof_step_flip] at hb
    have hm : (Res.mk ∅ ((Sum.inl PUnit.unit, V), m) :
        Res 𝔸 (((PUnit ⊕ PUnit) × RA.View 𝔸) × Mem 𝔸)) ∈
        {o | o = Res.mk ∅ ((Sum.inl PUnit.unit, V), m) ∨
          o = Res.mk ∅ ((Sum.inr PUnit.unit, V), m)} := Or.inl rfl
    rw [Option.some.inj hb] at hm
    exact hm

theorem proof_localAct_read (l : 𝔸) (V : RA.View 𝔸) : (mach 𝔸).LocalAct ⟨SEOpD16.read, (l, V)⟩ where
  safe := fun {h g w} h0 hj => by
    obtain ⟨c, e, hV⟩ := proof_read_ne_none h0
    rw [proof_step_read (FMap.excl_join_val_left hj e) hV]
    exact Option.some_ne_none _
  frame := fun {h g w} _ _ b _ h0 hj hstep hmem hsub _ _ => by
    obtain ⟨b, V'⟩ : Val 𝔸 × RA.View 𝔸 := b
    obtain ⟨c, e, -⟩ := proof_read_ne_none h0
    obtain ⟨-, -, -, -, rfl⟩ := proof_read_mem (FMap.excl_join_val_left hj e) hstep hmem hsub
    exact ⟨h, hj⟩
  move := fun {h g w} _ _ b _ h' g₂ w₂ h0 hj hstep hmem hsub _ _ hj' hj₂ _ => by
    obtain ⟨b, V'⟩ : Val 𝔸 × RA.View 𝔸 := b
    obtain ⟨c, e, hV⟩ := proof_read_ne_none h0
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := proof_read_mem (FMap.excl_join_val_left hj e) hstep hmem hsub
    obtain rfl := join_cancel hj hj'
    exact ⟨w₂, _, hj₂, proof_step_read (FMap.excl_join_val_left hj₂ e) hV, Set.mem_singleton _⟩

theorem proof_localAct_write (l : 𝔸) (v : Val 𝔸) (V : RA.View 𝔸) :
    (mach 𝔸).LocalAct ⟨SEOpD16.write, ((l, v), V)⟩ where
  safe := fun {h g w} h0 hj => by
    obtain ⟨c, e, hV⟩ := proof_write_ne_none h0
    rw [proof_step_write (FMap.excl_join_val_left hj e) hV]
    exact Option.some_ne_none _
  frame := fun {h g w} _ _ b _ h0 hj hstep hmem hsub _ _ => by
    obtain ⟨b, V'⟩ : PUnit × RA.View 𝔸 := b
    obtain ⟨c, e, -⟩ := proof_write_ne_none h0
    obtain ⟨-, -, t, ht, -, -, -, rfl⟩ := proof_write_mem (FMap.excl_join_val_left hj e) hstep hmem hsub
    exact ⟨_, proof_join_wr hj (FMap.excl_not_mem_right hj (FMap.mem_dom_of_eq_some e)) t ht v V⟩
  move := fun {h g w} _ _ b _ h' g₂ w₂ h0 hj hstep hmem hsub _ _ hj' hj₂ _ => by
    obtain ⟨b, V'⟩ : PUnit × RA.View 𝔸 := b
    obtain ⟨c, e, hV⟩ := proof_write_ne_none h0
    have hl := FMap.mem_dom_of_eq_some e
    obtain ⟨-, rfl, t, ht, h1, h2, rfl, rfl⟩ :=
      proof_write_mem (FMap.excl_join_val_left hj e) hstep hmem hsub
    obtain rfl := join_cancel hj' (proof_join_wr hj (FMap.excl_not_mem_right hj hl) t ht v V)
    exact ⟨_, _, proof_join_wr hj₂ (FMap.excl_not_mem_right hj₂ hl) t ht v V,
      proof_step_write (FMap.excl_join_val_left hj₂ e) hV, t, ht, h1, h2, rfl⟩

theorem proof_localAct_alloc (v : Val 𝔸) (V : RA.View 𝔸) : (mach 𝔸).LocalAct ⟨SEOpD16.alloc, (v, V)⟩ where
  safe := fun _ _ => by
    rw [proof_step_alloc]
    exact Option.some_ne_none _
  frame := fun {h g w} _ _ b _ _ hj hstep hmem hsub _ _ => by
    obtain ⟨b, V'⟩ : 𝔸 × RA.View 𝔸 := b
    obtain ⟨-, hb, -, -, t, ht, -, rfl⟩ := proof_alloc_mem hstep hmem hsub
    refine ⟨_, proof_join_wr hj (fun hin => hb ?_) t ht v V⟩
    rw [mem_w1 _ _ _ hj]
    exact Finset.mem_union_right _ (FMap.dom_subset_supp g hin)
  move := fun {h g w} _ B b _ h' g₂ w₂ _ hj hstep hmem hsub _ _ hj' hj₂ hd => by
    obtain ⟨b, V'⟩ : 𝔸 × RA.View 𝔸 := b
    obtain ⟨rfl, hb, hbv, hbV, t, ht, rfl, rfl⟩ := proof_alloc_mem hstep hmem hsub
    rw [mem_w1 _ _ _ hj] at hb
    have hbh : b ∉ supp (𝔸 := 𝔸) h := fun hin => hb (Finset.mem_union_left _ hin)
    have hbg : b ∉ g.dom := fun hin =>
      hb (Finset.mem_union_right _ (FMap.dom_subset_supp g hin))
    have hbg₂ : b ∉ supp (𝔸 := 𝔸) g₂ := fun hin =>
      Finset.disjoint_left.1 hd (Finset.mem_singleton_self b) hin
    obtain rfl := join_cancel hj' (proof_join_wr hj hbg t ht v V)
    refine ⟨_, _, proof_join_wr hj₂ (fun hin => hbg₂ (FMap.dom_subset_supp g₂ hin)) t ht v V,
      proof_step_alloc v V w₂, b, t, ht, ?_, hbv, hbV, rfl⟩
    rw [mem_w1 _ _ _ hj₂]
    exact fun hin => (Finset.mem_union.1 hin).elim hbh hbg₂

theorem proof_localAct_free (l : 𝔸) (V : RA.View 𝔸) : (mach 𝔸).LocalAct ⟨SEOpD16.free, (l, V)⟩ where
  safe := fun {h g w} h0 hj => by
    obtain ⟨c, e, hV⟩ := proof_free_ne_none h0
    rw [proof_step_free (FMap.excl_join_val_left hj e) hV]
    exact Option.some_ne_none _
  frame := fun {h g w} _ _ b _ h0 hj hstep hmem hsub _ _ => by
    obtain ⟨b, V'⟩ : PUnit × RA.View 𝔸 := b
    obtain ⟨c, e, -⟩ := proof_free_ne_none h0
    obtain ⟨-, -, -, rfl⟩ := proof_free_mem (FMap.excl_join_val_left hj e) hstep hmem hsub
    exact ⟨_, FMap.join_erase_of_not_mem hj
      (FMap.excl_not_mem_right hj (FMap.mem_dom_of_eq_some e))⟩
  move := fun {h g w} _ _ b _ h' g₂ w₂ h0 hj hstep hmem hsub _ _ hj' hj₂ _ => by
    obtain ⟨b, V'⟩ : PUnit × RA.View 𝔸 := b
    obtain ⟨c, e, hV⟩ := proof_free_ne_none h0
    have hl := FMap.mem_dom_of_eq_some e
    obtain ⟨-, rfl, rfl, rfl⟩ := proof_free_mem (FMap.excl_join_val_left hj e) hstep hmem hsub
    obtain rfl := join_cancel hj' (FMap.join_erase_of_not_mem hj (FMap.excl_not_mem_right hj hl))
    exact ⟨_, _, FMap.join_erase_of_not_mem hj₂ (FMap.excl_not_mem_right hj₂ hl),
      proof_step_free (FMap.excl_join_val_left hj₂ e) hV, Set.mem_singleton _⟩

theorem proof_localAct_flip (u : PUnit) (V : RA.View 𝔸) : (mach 𝔸).LocalAct ⟨SEOpD16.flip, (u, V)⟩ where
  safe := fun _ _ => by
    rw [proof_step_flip]
    exact Option.some_ne_none _
  frame := fun {h g w} _ _ b _ _ hj hstep hmem hsub _ _ => by
    obtain ⟨b, V'⟩ : (PUnit ⊕ PUnit) × RA.View 𝔸 := b
    obtain ⟨-, -, rfl⟩ := proof_flip_mem hstep hmem hsub
    exact ⟨h, hj⟩
  move := fun {h g w} _ _ b _ h' g₂ w₂ _ hj hstep hmem hsub _ _ hj' hj₂ _ => by
    obtain ⟨b, V'⟩ : (PUnit ⊕ PUnit) × RA.View 𝔸 := b
    obtain ⟨rfl, rfl, rfl⟩ := proof_flip_mem hstep hmem hsub
    obtain rfl := join_cancel hj hj'
    refine ⟨w₂, _, hj₂, proof_step_flip u V' w₂, ?_⟩
    rcases b with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem proof_localAct : ∀ a : (asig 𝔸).Act, (mach 𝔸).LocalAct a := by
  rintro ⟨k, arg⟩
  cases k with
  | read => exact proof_localAct_read (𝔸 := 𝔸) arg.1 arg.2
  | write => exact proof_localAct_write (𝔸 := 𝔸) arg.1.1 arg.1.2 arg.2
  | alloc => exact proof_localAct_alloc (𝔸 := 𝔸) arg.1 arg.2
  | free => exact proof_localAct_free (𝔸 := 𝔸) arg.1 arg.2
  | flip => exact proof_localAct_flip (𝔸 := 𝔸) arg.1 arg.2

end RAV

end SSA
