module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Act.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Act.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

theorem FMap.proof_insert_eq_self {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸] {m : FMap 𝔸 β} {a : 𝔸} {b : β}
    (e : m.val a = some b) : m.insert a b = m := by
  refine FMap.ext_val (funext fun x => ?_)
  by_cases h : x = a
  · rw [h, FMap.val_insert_self, e]
  · rw [FMap.val_insert_of_ne _ h]

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Acc

variable {R : Type} [Nominal 𝔸 R]

theorem proof_acc_none {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)}
    (e : m.val l = none) : acc l V m U = none := by
  show (m.val l).bind _ = _
  rw [e]
  rfl

theorem proof_acc_race {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)} {h : Hist 𝔸}
    (e : m.val l = some ⟨h⟩) (hV : V.ts l < h.firstTs) : acc l V m U = none := by
  show (m.val l).bind _ = _
  rw [e]
  exact RA.ifp hV

theorem proof_acc_some {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)} {h : Hist 𝔸}
    (e : m.val l = some ⟨h⟩) (hV : h.firstTs ≤ V.ts l) :
    acc l V m U = some {o | ∃ r h', (r, h') ∈ U h ∧ o = Res.mk ∅ (r, m.insert l ⟨h'⟩)} := by
  show (m.val l).bind _ = _
  rw [e]
  exact RA.ifn (Nat.not_lt.2 hV)

theorem proof_acc_ne_none {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)}
    (h0 : acc l V m U ≠ none) : ∃ h, m.val l = some ⟨h⟩ ∧ h.firstTs ≤ V.ts l := by
  cases e : m.val l with
  | none => exact (h0 (proof_acc_none e)).elim
  | some c =>
    refine ⟨c.val, rfl, ?_⟩
    by_contra hV
    exact h0 (proof_acc_race (h := c.val) e (Nat.not_le.1 hV))

theorem proof_acc_mem {l : 𝔸} {V : RA.View 𝔸} {m m' : Mem 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)} {h : Hist 𝔸}
    {B : Finset 𝔸} {r : R} {O : Set (Res 𝔸 (R × Mem 𝔸))} (e : m.val l = some ⟨h⟩)
    (hstep : acc l V m U = some O) (hmem : Res.mk B (r, m') ∈ O) (hsub : B ⊆ supp (r, m')) :
    h.firstTs ≤ V.ts l ∧ B = ∅ ∧ ∃ h', (r, h') ∈ U h ∧ m' = m.insert l ⟨h'⟩ := by
  obtain ⟨h₁, e₁, hV⟩ := proof_acc_ne_none (ne_none_of_eq_some hstep)
  obtain rfl : h₁ = h := Excl.mk.inj (Option.some.inj (e₁.symm.trans e))
  rw [proof_acc_some e hV] at hstep
  obtain rfl := Option.some.inj hstep
  obtain ⟨r₀, h', hx, heq⟩ := hmem
  obtain ⟨e', rfl⟩ := res_eq_empty heq hsub
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  exact ⟨hV, rfl, h', hx, rfl⟩

theorem proof_smul_out_acc (π : FinPerm 𝔸) (r : R) (m : Mem 𝔸) (l : 𝔸) (h' : Hist 𝔸) :
    π • (Res.mk ∅ (r, m.insert l ⟨h'⟩) : Res 𝔸 (R × Mem 𝔸)) =
      Res.mk ∅ (π • r, (π • m).insert (π l) ⟨π • h'⟩) := by
  rw [Res.smul_mk, Finset.map_empty]
  show Res.mk ∅ (π • r, π • m.insert l ⟨h'⟩) = _
  rw [FMap.smul_insert, Excl.smul_mk]

theorem proof_acc_smul (π : FinPerm 𝔸) (l : 𝔸) (V : RA.View 𝔸) (m : Mem 𝔸)
    (U U' : Hist 𝔸 → Set (R × Hist 𝔸)) (h1 : ∀ h x, x ∈ U h → π • x ∈ U' (π • h))
    (h2 : ∀ h x, x ∈ U' (π • h) → π⁻¹ • x ∈ U h) :
    acc (π l) (π • V) (π • m) U' = (acc l V m U).map fun O => (fun x => π • x) '' O := by
  cases e : m.val l with
  | none =>
    rw [proof_acc_none e, proof_acc_none (smul_val_none e)]
    rfl
  | some c =>
    have e' := smul_val_some (π := π) (h := c.val) e
    by_cases hV : c.val.firstTs ≤ V.ts l
    · rw [proof_acc_some (h := c.val) e hV, proof_acc_some e'
        (by rw [Hist.firstTs_smul, RA.View.smul_ts_apply]; exact hV)]
      show some _ = some _
      congr 1
      ext o
      constructor
      · rintro ⟨r, h', hx, rfl⟩
        refine ⟨_, ⟨π⁻¹ • r, π⁻¹ • h', h2 _ _ hx, rfl⟩, (proof_smul_out_acc π _ m l _).trans ?_⟩
        rw [smul_inv_smul, smul_inv_smul]
      · rintro ⟨_, ⟨r, h', hx, rfl⟩, rfl⟩
        exact ⟨π • r, π • h', h1 _ _ hx, proof_smul_out_acc π r m l h'⟩
    · rw [proof_acc_race (h := c.val) e (Nat.not_le.1 hV), proof_acc_race e'
        (by rw [Hist.firstTs_smul, RA.View.smul_ts_apply]; exact Nat.not_le.1 hV)]
      rfl

theorem proof_acc_supp {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)}
    {s : Finset 𝔸} {O : Set (Res 𝔸 (R × Mem 𝔸))} (hstep : acc l V m U = some O)
    (hU : ∀ h x, x ∈ U h → supp (𝔸 := 𝔸) x ⊆ s ∪ supp h) : ∀ o ∈ O, supp (𝔸 := 𝔸) o ⊆ s ∪ supp m := by
  obtain ⟨h, e, hV⟩ := proof_acc_ne_none (ne_none_of_eq_some hstep)
  rw [proof_acc_some e hV] at hstep
  obtain rfl := Option.some.inj hstep
  rintro _ ⟨r, h', hx, rfl⟩ a ha
  rw [Res.supp_mk, Finset.sdiff_empty, supp_prod] at ha
  have hx' := hU h _ hx
  rw [supp_prod] at hx'
  have hh : ∀ a, a ∈ s ∪ supp h → a ∈ s ∪ supp m := fun a ha =>
    (Finset.mem_union.1 ha).elim (Finset.mem_union_left _)
      fun h1 => Finset.mem_union_right _ (supp_hist_subset e h1)
  rcases Finset.mem_union.1 ha with ha | ha
  · exact hh a (hx' (Finset.mem_union_left _ ha))
  · have := FMap.supp_insert_subset m l (⟨h'⟩ : Excl (Hist 𝔸)) ha
    rw [Excl.supp_mk, Finset.mem_insert, Finset.mem_union] at this
    rcases this with rfl | h1 | h1
    · exact Finset.mem_union_right _ (FMap.dom_subset_supp m (FMap.mem_dom_of_eq_some e))
    · exact Finset.mem_union_right _ h1
    · exact hh a (hx' (Finset.mem_union_right _ h1))

theorem proof_acc_not_blocked {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)}
    (hU : ∀ h, (U h).Nonempty) : acc l V m U ≠ some ∅ := by
  intro hb
  obtain ⟨h, e, hV⟩ := proof_acc_ne_none (ne_none_of_eq_some hb)
  rw [proof_acc_some e hV] at hb
  obtain ⟨⟨r, h'⟩, hx⟩ := hU h
  have hm : (Res.mk ∅ (r, m.insert l ⟨h'⟩) : Res 𝔸 (R × Mem 𝔸)) ∈
      {o | ∃ r h', (r, h') ∈ U h ∧ o = Res.mk ∅ (r, m.insert l ⟨h'⟩)} := ⟨r, h', hx, rfl⟩
  rw [Option.some.inj hb] at hm
  exact hm

theorem proof_acc_safe {l : 𝔸} {V : RA.View 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)} {h g w : Mem 𝔸}
    (h0 : acc l V h U ≠ none) (hj : Join h g w) : acc l V w U ≠ none := by
  obtain ⟨c, e, hV⟩ := proof_acc_ne_none h0
  rw [proof_acc_some (FMap.excl_join_val_left hj e) hV]
  exact Option.some_ne_none _

theorem proof_acc_frame {l : 𝔸} {V : RA.View 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)} {h g w w' : Mem 𝔸}
    {B : Finset 𝔸} {r : R} {O : Set (Res 𝔸 (R × Mem 𝔸))} (h0 : acc l V h U ≠ none)
    (hj : Join h g w) (hstep : acc l V w U = some O) (hmem : Res.mk B (r, w') ∈ O)
    (hsub : B ⊆ supp (r, w')) : ∃ h', Join h' g w' := by
  obtain ⟨c, e, -⟩ := proof_acc_ne_none h0
  obtain ⟨-, -, h', -, rfl⟩ := proof_acc_mem (FMap.excl_join_val_left hj e) hstep hmem hsub
  exact ⟨_, FMap.join_insert_of_not_mem hj
    (FMap.excl_not_mem_right hj (FMap.mem_dom_of_eq_some e)) _⟩

theorem proof_acc_move {l : 𝔸} {V : RA.View 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)}
    {h g w w' h' g₂ w₂ : Mem 𝔸} {B : Finset 𝔸} {r : R} {O : Set (Res 𝔸 (R × Mem 𝔸))}
    (h0 : acc l V h U ≠ none) (hj : Join h g w) (hstep : acc l V w U = some O)
    (hmem : Res.mk B (r, w') ∈ O) (hsub : B ⊆ supp (r, w')) (hj' : Join h' g w')
    (hj₂ : Join h g₂ w₂) : ∃ w₂' O₂, Join h' g₂ w₂' ∧ acc l V w₂ U = some O₂ ∧ Res.mk B (r, w₂') ∈ O₂ := by
  obtain ⟨c, e, hV⟩ := proof_acc_ne_none h0
  have hl := FMap.mem_dom_of_eq_some e
  obtain ⟨-, rfl, h'', hx, rfl⟩ := proof_acc_mem (FMap.excl_join_val_left hj e) hstep hmem hsub
  obtain rfl := join_cancel hj' (FMap.join_insert_of_not_mem hj (FMap.excl_not_mem_right hj hl) _)
  exact ⟨_, _, FMap.join_insert_of_not_mem hj₂ (FMap.excl_not_mem_right hj₂ hl) _,
    proof_acc_some (FMap.excl_join_val_left hj₂ e) hV, r, h'', hx, rfl⟩

end Acc

omit [Infinite 𝔸] in
theorem proof_smul_casVw (π : FinPerm 𝔸) (l : 𝔸) (V : RA.View 𝔸) (e : Val 𝔸 × RA.View 𝔸) (t : ℕ) :
    π • casVw l V e t = casVw (π l) (π • V) (π • e) t := by
  unfold casVw
  rw [RA.View.smul_sup, RA.View.smul_sup, RA.View.smul_pt]
  rfl

omit [Infinite 𝔸] in
theorem proof_le_casVw (l : 𝔸) (V : RA.View 𝔸) (e : Val 𝔸 × RA.View 𝔸) (t : ℕ) : V ≤ casVw l V e t :=
  (RA.View.le_sup_left V e.2).trans (RA.View.le_sup_left _ _)

omit [Infinite 𝔸] in
theorem proof_casUpd_smul (π : FinPerm 𝔸) {l : 𝔸} {w w' : Val 𝔸} {V : RA.View 𝔸} {h : Hist 𝔸}
    {x : ((Val 𝔸 ⊕ PUnit.{1}) × RA.View 𝔸) × Hist 𝔸} (hx : x ∈ casUpd l w w' V h) :
    π • x ∈ casUpd (π l) (π • w) (π • w') (π • V) (π • h) := by
  obtain ⟨t, e, hr, hx⟩ := hx
  refine ⟨t, π • e, by rw [RA.View.smul_ts_apply]; exact hr.smul π, ?_⟩
  rcases hx with ⟨hne, rfl⟩ | ⟨heq, hn, rfl⟩
  · exact Or.inl ⟨fun h1 => hne (MulAction.injective π h1), rfl⟩
  · refine Or.inr ⟨congrArg (π • ·) heq, by rw [Hist.smul_msg, hn]; rfl, ?_⟩
    show ((Sum.inr PUnit.unit, π • casVw l V e t),
        π • h.add (t + 1) (Nat.succ_pos t) (w', casVw l V e t)) = _
    rw [Hist.smul_add]
    show ((Sum.inr PUnit.unit, π • casVw l V e t),
        (π • h).add (t + 1) (Nat.succ_pos t) (π • w', π • casVw l V e t)) = _
    rw [proof_smul_casVw]

omit [Infinite 𝔸] in
theorem proof_xchgUpd_smul (π : FinPerm 𝔸) {l : 𝔸} {w' : Val 𝔸} {V : RA.View 𝔸} {h : Hist 𝔸}
    {x : (Val 𝔸 × RA.View 𝔸) × Hist 𝔸} (hx : x ∈ xchgUpd l w' V h) :
    π • x ∈ xchgUpd (π l) (π • w') (π • V) (π • h) := by
  obtain ⟨t, e, hr, hn, rfl⟩ := hx
  refine ⟨t, π • e, by rw [RA.View.smul_ts_apply]; exact hr.smul π,
    by rw [Hist.smul_msg, hn]; rfl, ?_⟩
  show ((π • e.1, π • casVw l V e t),
      π • h.add (t + 1) (Nat.succ_pos t) (w', casVw l V e t)) = _
  rw [Hist.smul_add]
  show ((π • e.1, π • casVw l V e t),
      (π • h).add (t + 1) (Nat.succ_pos t) (π • w', π • casVw l V e t)) = _
  rw [proof_smul_casVw]
  rfl

omit [Infinite 𝔸] in
theorem proof_unsUpd_smul (π : FinPerm 𝔸) {l : 𝔸} {V : RA.View 𝔸} {h : Hist 𝔸}
    {x : (Val 𝔸 × RA.View 𝔸) × Hist 𝔸} (hx : x ∈ unsUpd l V h) :
    π • x ∈ unsUpd (π l) (π • V) (π • h) := by
  obtain ⟨t, e, t', ht', hr, hn, h1, h2, rfl⟩ := hx
  refine ⟨t, π • e, t', ht', by rw [RA.View.smul_ts_apply]; exact hr.smul π,
    by rw [Hist.smul_msg, hn]; rfl, ?_, by rw [Hist.lastTs_smul]; exact h2, ?_⟩
  · have : (π • V ⊔ (π • e).2) = π • (V ⊔ e.2) := rfl
    rw [this, RA.View.smul_ts_apply]
    exact h1
  · show ((π • e.1, π • (V ⊔ e.2).set l t'), π • Hist.one t' ht' (e.1, (V ⊔ e.2).set l t')) = _
    rw [Hist.smul_one]
    show ((π • e.1, π • (V ⊔ e.2).set l t'), Hist.one t' ht' (π • e.1, π • (V ⊔ e.2).set l t')) = _
    rw [RA.View.smul_set]
    rfl

theorem proof_casUpd_supp {l : 𝔸} {w w' : Val 𝔸} {V : RA.View 𝔸} {h : Hist 𝔸}
    {x : ((Val 𝔸 ⊕ PUnit.{1}) × RA.View 𝔸) × Hist 𝔸} (hx : x ∈ casUpd l w w' V h) :
    supp (𝔸 := 𝔸) x ⊆ supp (((l, w, w'), V) : (𝔸 × Val 𝔸 × Val 𝔸) × RA.View 𝔸) ∪ supp h := by
  obtain ⟨t, e, hr, hx⟩ := hx
  have he := Hist.supp_msg_subset hr.1
  rw [supp_prod] at he
  have hV : ∀ a, a ∈ supp (𝔸 := 𝔸) (V ⊔ e.2) → a ∈ supp (𝔸 := 𝔸) V ∨ a ∈ supp (𝔸 := 𝔸) h :=
    fun a ha => (Finset.mem_union.1 (RA.View.supp_sup_subset _ _ ha)).imp id
      fun h1 => he (Finset.mem_union_right _ h1)
  have hc : ∀ a, a ∈ supp (𝔸 := 𝔸) (casVw l V e t) →
      a = l ∨ a ∈ supp (𝔸 := 𝔸) V ∨ a ∈ supp (𝔸 := 𝔸) h := fun a ha => by
    rcases Finset.mem_union.1 (RA.View.supp_sup_subset _ _ ha) with h1 | h1
    · exact Or.inr (hV a h1)
    · exact Or.inl (Finset.mem_singleton.1 (RA.View.supp_pt_subset l _ h1))
  intro a ha
  simp only [supp_prod, Finset.mem_union, supp_name, Finset.mem_singleton]
  rcases hx with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
  · simp only [supp_prod, Finset.mem_union] at ha
    rcases ha with (ha | ha) | ha
    · exact Or.inr (he (Finset.mem_union_left _
        (supp_map_subset (Sum.inl : Val 𝔸 → Val 𝔸 ⊕ PUnit.{1}) (fun _ _ => rfl) e.1 ha)))
    · exact (hV a ha).imp (fun h1 => Or.inr h1) id
    · exact Or.inr ha
  · simp only [supp_prod, Finset.mem_union] at ha
    rcases ha with (ha | ha) | ha
    · have := supp_map_subset (Sum.inr : PUnit.{1} → Val 𝔸 ⊕ PUnit.{1}) (fun _ _ => rfl)
        PUnit.unit ha
      rw [Std.supp_punit] at this
      cases this
    · have := hc a ha
      tauto
    · have := Hist.supp_add_subset h (t + 1) (Nat.succ_pos t) (w', casVw l V e t) ha
      simp only [supp_prod, Finset.mem_union] at this
      rcases this with h1 | h1 | h1
      · exact Or.inr h1
      · exact Or.inl (Or.inl (Or.inr (Or.inr h1)))
      · have := hc a h1
        tauto

theorem proof_xchgUpd_supp {l : 𝔸} {w' : Val 𝔸} {V : RA.View 𝔸} {h : Hist 𝔸}
    {x : (Val 𝔸 × RA.View 𝔸) × Hist 𝔸} (hx : x ∈ xchgUpd l w' V h) :
    supp (𝔸 := 𝔸) x ⊆ supp (((l, w'), V) : (𝔸 × Val 𝔸) × RA.View 𝔸) ∪ supp h := by
  obtain ⟨t, e, hr, -, rfl⟩ := hx
  have he := Hist.supp_msg_subset hr.1
  rw [supp_prod] at he
  have hc : ∀ a, a ∈ supp (𝔸 := 𝔸) (casVw l V e t) →
      a = l ∨ a ∈ supp (𝔸 := 𝔸) V ∨ a ∈ supp (𝔸 := 𝔸) h := fun a ha => by
    rcases Finset.mem_union.1 (RA.View.supp_sup_subset _ _ ha) with h1 | h1
    · exact Or.inr ((Finset.mem_union.1 (RA.View.supp_sup_subset _ _ h1)).imp id
        fun h2 => he (Finset.mem_union_right _ h2))
    · exact Or.inl (Finset.mem_singleton.1 (RA.View.supp_pt_subset l _ h1))
  intro a ha
  simp only [supp_prod, Finset.mem_union, supp_name, Finset.mem_singleton] at ha ⊢
  rcases ha with (ha | ha) | ha
  · exact Or.inr (he (Finset.mem_union_left _ ha))
  · have := hc a ha
    tauto
  · have := Hist.supp_add_subset h (t + 1) (Nat.succ_pos t) (w', casVw l V e t) ha
    simp only [supp_prod, Finset.mem_union] at this
    rcases this with h1 | h1 | h1
    · exact Or.inr h1
    · exact Or.inl (Or.inl (Or.inr h1))
    · have := hc a h1
      tauto

theorem proof_unsUpd_supp {l : 𝔸} {V : RA.View 𝔸} {h : Hist 𝔸} {x : (Val 𝔸 × RA.View 𝔸) × Hist 𝔸}
    (hx : x ∈ unsUpd l V h) :
    supp (𝔸 := 𝔸) x ⊆ supp ((l, V) : 𝔸 × RA.View 𝔸) ∪ supp h := by
  obtain ⟨t, e, t', ht', hr, -, -, -, rfl⟩ := hx
  have he := Hist.supp_msg_subset hr.1
  rw [supp_prod] at he
  have hV : ∀ a, a ∈ supp (𝔸 := 𝔸) ((V ⊔ e.2).set l t') →
      a = l ∨ a ∈ supp (𝔸 := 𝔸) V ∨ a ∈ supp (𝔸 := 𝔸) h := fun a ha => by
    rcases Finset.mem_insert.1 (RA.View.supp_set_subset _ l t' ha) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ((Finset.mem_union.1 (RA.View.supp_sup_subset _ _ h1)).imp id
        fun h2 => he (Finset.mem_union_right _ h2))
  intro a ha
  simp only [supp_prod, Finset.mem_union, supp_name, Finset.mem_singleton, Hist.supp_one] at ha ⊢
  rcases ha with (ha | ha) | (ha | ha)
  · exact Or.inr (he (Finset.mem_union_left _ ha))
  · have := hV a ha
    tauto
  · exact Or.inr (he (Finset.mem_union_left _ ha))
  · have := hV a ha
    tauto

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_casUpd_nonempty [DecidableEq 𝔸] (l : 𝔸) (w w' : Val 𝔸) (V : RA.View 𝔸) (h : Hist 𝔸) :
    (casUpd l w w' V h).Nonempty := by
  by_cases hw : h.last.1 = w
  · exact ⟨_, h.lastTs, h.last, h.reads_last _, Or.inr ⟨hw, by
      by_contra hn
      exact Nat.not_succ_le_self _ (Hist.le_lastTs hn), rfl⟩⟩
  · exact ⟨_, h.lastTs, h.last, h.reads_last _, Or.inl ⟨hw, rfl⟩⟩

omit [Infinite 𝔸] in
theorem proof_xchgUpd_nonempty (l : 𝔸) (w' : Val 𝔸) (V : RA.View 𝔸) (h : Hist 𝔸) :
    (xchgUpd l w' V h).Nonempty :=
  ⟨_, h.lastTs, h.last, h.reads_last _, by
    by_contra hn
    exact Nat.not_succ_le_self _ (Hist.le_lastTs hn), rfl⟩

omit [Infinite 𝔸] in
theorem proof_unsUpd_nonempty (l : 𝔸) (V : RA.View 𝔸) (h : Hist 𝔸) : (unsUpd l V h).Nonempty :=
  ⟨_, h.lastTs, h.last, max ((V ⊔ h.last.2).ts l) h.lastTs + 1, Nat.succ_pos _, h.reads_last _, by
    by_contra hn
    exact Nat.not_succ_le_self _ (Hist.le_lastTs hn),
    Nat.lt_succ_of_le (le_max_left _ _), Nat.lt_succ_of_le (le_max_right _ _), rfl⟩

theorem proof_restrict_incl : (mach 𝔸).restrict (incl 𝔸) = RAV.mach 𝔸 := by
  show (⟨_⟩ : Machine 𝔸 (RAV.asig 𝔸) (Mem 𝔸)) = ⟨_⟩
  congr 1
  funext a m
  obtain ⟨k, arg⟩ := a
  have hid : ∀ o, Res.map (Machine.backOut (W := Mem 𝔸) (incl 𝔸) k)
      (Machine.backOut_smul (incl 𝔸) k) o = o := fun o => by
    induction o using Res.ind with
    | h B x => rfl
  show (RAV.step k arg m).map (fun O => Res.map (Machine.backOut (W := Mem 𝔸) (incl 𝔸) k)
      (Machine.backOut_smul (incl 𝔸) k) '' O) = RAV.step k arg m
  cases RAV.step k arg m with
  | none => rfl
  | some O =>
    show some _ = some _
    congr 1
    ext o
    constructor
    · rintro ⟨o', ho', rfl⟩
      rw [hid]
      exact ho'
    · exact fun ho => ⟨o, ho, hid o⟩

theorem proof_cas_ne_none {l : 𝔸} {w w' : Val 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸}
    (h0 : (mach 𝔸).step ⟨.inr .cas, ((l, w, w'), V)⟩ m ≠ none) :
    ∃ h, m.val l = some ⟨h⟩ ∧ h.firstTs ≤ V.ts l :=
  proof_acc_ne_none h0

theorem proof_xchg_ne_none {l : 𝔸} {w' : Val 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸}
    (h0 : (mach 𝔸).step ⟨.inr .xchg, ((l, w'), V)⟩ m ≠ none) :
    ∃ h, m.val l = some ⟨h⟩ ∧ h.firstTs ≤ V.ts l :=
  proof_acc_ne_none h0

theorem proof_unshare_ne_none {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸}
    (h0 : (mach 𝔸).step ⟨.inr .unshare, (l, V)⟩ m ≠ none) :
    ∃ h, m.val l = some ⟨h⟩ ∧ h.firstTs ≤ V.ts l :=
  proof_acc_ne_none h0

theorem proof_cas_mem {l : 𝔸} {w w' : Val 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {h : Hist 𝔸}
    {B : Finset 𝔸} {b : Val 𝔸 ⊕ PUnit.{1}}
    {O : Set (Res 𝔸 (((Val 𝔸 ⊕ PUnit.{1}) × RA.View 𝔸) × Mem 𝔸))} (e : m.val l = some ⟨h⟩)
    (hstep : (mach 𝔸).step ⟨.inr .cas, ((l, w, w'), V)⟩ m = some O)
    (hmem : Res.mk B ((b, V'), m') ∈ O) (hsub : B ⊆ supp ((b, V'), m')) :
    h.firstTs ≤ V.ts l ∧ B = ∅ ∧ ∃ t e, h.Reads (V.ts l) t e ∧
      ((e.1 ≠ w ∧ b = Sum.inl e.1 ∧ V' = V ⊔ e.2 ∧ m' = m) ∨
        (e.1 = w ∧ h.msg (t + 1) = none ∧ b = Sum.inr PUnit.unit ∧ V' = casVw l V e t ∧
          m' = m.insert l ⟨h.add (t + 1) (Nat.succ_pos t) (w', V')⟩)) := by
  obtain ⟨hV, hB, h', ⟨t, e₁, hr, hx⟩, rfl⟩ := proof_acc_mem e hstep hmem hsub
  refine ⟨hV, hB, t, e₁, hr, ?_⟩
  rcases hx with ⟨hne, heq⟩ | ⟨hw, hn, heq⟩
  · obtain ⟨e', rfl⟩ := Prod.mk.inj heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    exact Or.inl ⟨hne, rfl, rfl, FMap.proof_insert_eq_self e⟩
  · obtain ⟨e', rfl⟩ := Prod.mk.inj heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    exact Or.inr ⟨hw, hn, rfl, rfl, rfl⟩

theorem proof_xchg_mem {l : 𝔸} {w' : Val 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {h : Hist 𝔸}
    {B : Finset 𝔸} {b : Val 𝔸} {O : Set (Res 𝔸 ((Val 𝔸 × RA.View 𝔸) × Mem 𝔸))}
    (e : m.val l = some ⟨h⟩) (hstep : (mach 𝔸).step ⟨.inr .xchg, ((l, w'), V)⟩ m = some O)
    (hmem : Res.mk B ((b, V'), m') ∈ O) (hsub : B ⊆ supp ((b, V'), m')) :
    h.firstTs ≤ V.ts l ∧ B = ∅ ∧ ∃ t e, h.Reads (V.ts l) t e ∧ h.msg (t + 1) = none ∧ b = e.1 ∧
      V' = casVw l V e t ∧ m' = m.insert l ⟨h.add (t + 1) (Nat.succ_pos t) (w', V')⟩ := by
  obtain ⟨hV, hB, h', ⟨t, e₁, hr, hn, heq⟩, rfl⟩ := proof_acc_mem e hstep hmem hsub
  obtain ⟨e', rfl⟩ := Prod.mk.inj heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  exact ⟨hV, hB, t, e₁, hr, hn, rfl, rfl, rfl⟩

theorem proof_unshare_mem {l : 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {h : Hist 𝔸} {B : Finset 𝔸}
    {b : Val 𝔸} {O : Set (Res 𝔸 ((Val 𝔸 × RA.View 𝔸) × Mem 𝔸))} (e : m.val l = some ⟨h⟩)
    (hstep : (mach 𝔸).step ⟨.inr .unshare, (l, V)⟩ m = some O)
    (hmem : Res.mk B ((b, V'), m') ∈ O) (hsub : B ⊆ supp ((b, V'), m')) :
    h.firstTs ≤ V.ts l ∧ B = ∅ ∧ ∃ t e t', ∃ ht' : 0 < t', h.Reads (V.ts l) t e ∧
      h.msg (t + 1) = none ∧ (V ⊔ e.2).ts l < t' ∧ h.lastTs < t' ∧ b = e.1 ∧
      V' = (V ⊔ e.2).set l t' ∧ m' = wr m l t' ht' e.1 (V ⊔ e.2) := by
  obtain ⟨hV, hB, h', ⟨t, e₁, t', ht', hr, hn, h1, h2, heq⟩, rfl⟩ := proof_acc_mem e hstep hmem hsub
  obtain ⟨e', rfl⟩ := Prod.mk.inj heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  exact ⟨hV, hB, t, e₁, t', ht', hr, hn, h1, h2, rfl, rfl, rfl⟩

theorem proof_equivariant : (mach 𝔸).Equivariant := by
  rintro π ⟨k, arg⟩ m
  rcases k with k | (_ | _ | _ | _)
  · exact RAV.equivariant π ⟨k, arg⟩ m
  · exact RAV.equivariant π ⟨SEOpD16.alloc, arg⟩ m
  · obtain ⟨⟨l, w, w'⟩, V⟩ : (𝔸 × Val 𝔸 × Val 𝔸) × RA.View 𝔸 := arg
    refine proof_acc_smul π l V m (casUpd l w w' V) (casUpd (π l) (π • w) (π • w') (π • V))
      (fun h x hx => proof_casUpd_smul π hx) fun h x hx => ?_
    have := proof_casUpd_smul π⁻¹ hx
    rwa [FinPerm.inv_apply_self, inv_smul_smul, inv_smul_smul, inv_smul_smul, inv_smul_smul] at this
  · obtain ⟨⟨l, w'⟩, V⟩ : (𝔸 × Val 𝔸) × RA.View 𝔸 := arg
    refine proof_acc_smul π l V m (xchgUpd l w' V) (xchgUpd (π l) (π • w') (π • V))
      (fun h x hx => proof_xchgUpd_smul π hx) fun h x hx => ?_
    have := proof_xchgUpd_smul π⁻¹ hx
    rwa [FinPerm.inv_apply_self, inv_smul_smul, inv_smul_smul, inv_smul_smul] at this
  · obtain ⟨l, V⟩ : 𝔸 × RA.View 𝔸 := arg
    refine proof_acc_smul π l V m (unsUpd l V) (unsUpd (π l) (π • V))
      (fun h x hx => proof_unsUpd_smul π hx) fun h x hx => ?_
    have := proof_unsUpd_smul π⁻¹ hx
    rwa [FinPerm.inv_apply_self, inv_smul_smul, inv_smul_smul] at this

theorem proof_noInvent : (mach 𝔸).NoInvent := by
  rintro ⟨k, arg⟩ m
  rw [ActSig.supp_act]
  rcases k with k | (_ | _ | _ | _)
  · intro O hstep o ho
    have := RAV.noInvent ⟨k, arg⟩ m O hstep o ho
    rwa [ActSig.supp_act] at this
  · intro O hstep o ho
    have := RAV.noInvent ⟨SEOpD16.alloc, arg⟩ m O hstep o ho
    rwa [ActSig.supp_act] at this
  · obtain ⟨⟨l, w, w'⟩, V⟩ : (𝔸 × Val 𝔸 × Val 𝔸) × RA.View 𝔸 := arg
    intro O hstep
    exact proof_acc_supp hstep fun h x hx => proof_casUpd_supp hx
  · obtain ⟨⟨l, w'⟩, V⟩ : (𝔸 × Val 𝔸) × RA.View 𝔸 := arg
    intro O hstep
    exact proof_acc_supp hstep fun h x hx => proof_xchgUpd_supp hx
  · obtain ⟨l, V⟩ : 𝔸 × RA.View 𝔸 := arg
    intro O hstep
    exact proof_acc_supp hstep fun h x hx => proof_unsUpd_supp hx

theorem proof_not_blocked (a : (asigV 𝔸).Act) (m : Mem 𝔸) : (mach 𝔸).step a m ≠ some ∅ := by
  obtain ⟨k, arg⟩ := a
  rcases k with k | (_ | _ | _ | _)
  · exact RAV.not_blocked ⟨k, arg⟩ m
  · exact RAV.not_blocked ⟨SEOpD16.alloc, arg⟩ m
  · obtain ⟨⟨l, w, w'⟩, V⟩ : (𝔸 × Val 𝔸 × Val 𝔸) × RA.View 𝔸 := arg
    exact proof_acc_not_blocked fun h => proof_casUpd_nonempty l w w' V h
  · obtain ⟨⟨l, w'⟩, V⟩ : (𝔸 × Val 𝔸) × RA.View 𝔸 := arg
    exact proof_acc_not_blocked fun h => proof_xchgUpd_nonempty l w' V h
  · obtain ⟨l, V⟩ : 𝔸 × RA.View 𝔸 := arg
    exact proof_acc_not_blocked fun h => proof_unsUpd_nonempty l V h

theorem proof_localAct_inl (k : SEOpD16) (arg : (RAV.asig 𝔸).Arg k) : (mach 𝔸).LocalAct ⟨.inl k, arg⟩ :=
  have H := RAV.localAct (𝔸 := 𝔸) ⟨k, arg⟩
  have hs : supp (𝔸 := 𝔸) (⟨.inl k, arg⟩ : (asigV 𝔸).Act) =
      supp (⟨k, arg⟩ : (RAV.asig 𝔸).Act) := by
    rw [ActSig.supp_act, ActSig.supp_act]
    rfl
  { safe := fun h0 hj => H.safe h0 hj
    frame := fun h0 hj hstep hmem hsub hda hdw => H.frame h0 hj hstep hmem hsub (hs ▸ hda) hdw
    move := fun h0 hj hstep hmem hsub hda hdw hj' hj₂ hd =>
      H.move h0 hj hstep hmem hsub (hs ▸ hda) hdw hj' hj₂ hd }

theorem proof_localAct_allocAt (v : Val 𝔸) (V : RA.View 𝔸) :
    (mach 𝔸).LocalAct ⟨.inr .allocAt, (v, V)⟩ :=
  have H := RAV.localAct_alloc (𝔸 := 𝔸) v V
  have hs : supp (𝔸 := 𝔸) (⟨.inr .allocAt, (v, V)⟩ : (asigV 𝔸).Act) =
      supp (⟨SEOpD16.alloc, (v, V)⟩ : (RAV.asig 𝔸).Act) := by
    rw [ActSig.supp_act, ActSig.supp_act]
    rfl
  { safe := fun h0 hj => H.safe h0 hj
    frame := fun h0 hj hstep hmem hsub hda hdw => H.frame h0 hj hstep hmem hsub (hs ▸ hda) hdw
    move := fun h0 hj hstep hmem hsub hda hdw hj' hj₂ hd =>
      H.move h0 hj hstep hmem hsub (hs ▸ hda) hdw hj' hj₂ hd }

theorem proof_localAct_cas (l : 𝔸) (w w' : Val 𝔸) (V : RA.View 𝔸) :
    (mach 𝔸).LocalAct ⟨.inr .cas, ((l, w, w'), V)⟩ where
  safe := fun h0 hj => proof_acc_safe h0 hj
  frame := fun h0 hj hstep hmem hsub _ _ => proof_acc_frame h0 hj hstep hmem hsub
  move := fun h0 hj hstep hmem hsub _ _ hj' hj₂ _ => proof_acc_move h0 hj hstep hmem hsub hj' hj₂

theorem proof_localAct_xchg (l : 𝔸) (w' : Val 𝔸) (V : RA.View 𝔸) :
    (mach 𝔸).LocalAct ⟨.inr .xchg, ((l, w'), V)⟩ where
  safe := fun h0 hj => proof_acc_safe h0 hj
  frame := fun h0 hj hstep hmem hsub _ _ => proof_acc_frame h0 hj hstep hmem hsub
  move := fun h0 hj hstep hmem hsub _ _ hj' hj₂ _ => proof_acc_move h0 hj hstep hmem hsub hj' hj₂

theorem proof_localAct_unshare (l : 𝔸) (V : RA.View 𝔸) : (mach 𝔸).LocalAct ⟨.inr .unshare, (l, V)⟩ where
  safe := fun h0 hj => proof_acc_safe h0 hj
  frame := fun h0 hj hstep hmem hsub _ _ => proof_acc_frame h0 hj hstep hmem hsub
  move := fun h0 hj hstep hmem hsub _ _ hj' hj₂ _ => proof_acc_move h0 hj hstep hmem hsub hj' hj₂

theorem proof_localAct : ∀ a : (asigV 𝔸).Act, (mach 𝔸).LocalAct a := by
  rintro ⟨k, arg⟩
  rcases k with k | (_ | _ | _ | _)
  · exact proof_localAct_inl k arg
  · exact proof_localAct_allocAt (𝔸 := 𝔸) arg.1 arg.2
  · exact proof_localAct_cas (𝔸 := 𝔸) arg.1.1 arg.1.2.1 arg.1.2.2 arg.2
  · exact proof_localAct_xchg (𝔸 := 𝔸) arg.1.1 arg.1.2 arg.2
  · exact proof_localAct_unshare (𝔸 := 𝔸) arg.1 arg.2

theorem proof_view_le (k : (asig 𝔸).Kind) (v : (asig 𝔸).Arg k) (V : RA.View 𝔸) (m : Mem 𝔸)
    (B : Finset 𝔸) (b : (asig 𝔸).Ret k) (V' : RA.View 𝔸) (m' : Mem 𝔸)
    (hs : (mach 𝔸).ActStep (⟨k, (v, V)⟩ : (asigV 𝔸).Act) m B (b, V') m') : V ≤ V' := by
  rcases k with k | (_ | _ | _ | _)
  · exact (RAV.act_erase k v V m B b V' m' hs).2
  · exact (RAV.act_erase SEOpD16.alloc v V m B b V' m' hs).2
  · obtain ⟨l, w, w'⟩ : 𝔸 × Val 𝔸 × Val 𝔸 := v
    obtain ⟨O, hstep, hmem, hsub, -⟩ := hs
    obtain ⟨h, e, -⟩ := proof_cas_ne_none (ne_none_of_eq_some hstep)
    obtain ⟨-, -, t, e₁, -, hx⟩ := proof_cas_mem e hstep hmem hsub
    rcases hx with ⟨-, -, rfl, -⟩ | ⟨-, -, -, rfl, -⟩
    · exact RA.View.le_sup_left _ _
    · exact proof_le_casVw l V e₁ t
  · obtain ⟨l, w'⟩ : 𝔸 × Val 𝔸 := v
    obtain ⟨O, hstep, hmem, hsub, -⟩ := hs
    obtain ⟨h, e, -⟩ := proof_xchg_ne_none (ne_none_of_eq_some hstep)
    obtain ⟨-, -, t, e₁, -, -, -, rfl, -⟩ := proof_xchg_mem e hstep hmem hsub
    exact proof_le_casVw l V e₁ t
  · obtain ⟨O, hstep, hmem, hsub, -⟩ := hs
    obtain ⟨h, e, -⟩ := proof_unshare_ne_none (ne_none_of_eq_some hstep)
    obtain ⟨-, -, t, e₁, t', ht', -, -, h1, -, -, rfl, -⟩ := proof_unshare_mem e hstep hmem hsub
    exact (RA.View.le_sup_left V e₁.2).trans (RA.View.le_set (Nat.le_of_lt h1))

end Atomic

end RAV

end SSA
