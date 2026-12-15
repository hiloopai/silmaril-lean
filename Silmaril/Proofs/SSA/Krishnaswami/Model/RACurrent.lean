module

public import Silmaril.SSA.Krishnaswami.Model.RACurrent.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RACurrent.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

namespace RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

omit [Nominal 𝔸 𝕍] in
theorem Fits.proof_sup {w : Store 𝔸 𝕍} {V V' : View 𝔸} (h : Fits w V) (h' : Fits w V') :
    Fits w (V ⊔ V') := by
  intro y H e
  rw [View.sup_ts]
  rcases max_choice (V.ts y) (V'.ts y) with e' | e' <;> rw [e']
  · exact h y H e
  · exact h' y H e

section Out

variable {k₁ k₂ : 𝔸} {w : Store 𝔸 𝕍} {o₂ : Option (Cell 𝔸 𝕍)} {V₁ : View 𝔸}

omit [Nominal 𝔸 𝕍] in
theorem proof_hist_of_out {y : 𝔸} {H : Hist 𝔸 𝕍}
    (e : ((w.put k₂ o₂).put k₁ (some (.view V₁))).val y = some (.hist H)) :
    y ≠ k₁ ∧ ((y = k₂ ∧ o₂ = some (.hist H)) ∨ (y ≠ k₂ ∧ w.val y = some (.hist H))) := by
  by_cases h₁ : y = k₁
  · rw [h₁, Store.put_val_self] at e
    cases e
  · rw [Store.put_val_ne _ _ h₁] at e
    refine ⟨h₁, ?_⟩
    by_cases h₂ : y = k₂
    · rw [h₂, Store.put_val_self] at e
      exact Or.inl ⟨h₂, e⟩
    · rw [Store.put_val_ne _ _ h₂] at e
      exact Or.inr ⟨h₂, e⟩

omit [Nominal 𝔸 𝕍] in
theorem proof_fits_out {V' : View 𝔸}
    (h₁ : ∀ y H, y ≠ k₁ → y ≠ k₂ → w.val y = some (.hist H) → H.msg (V'.ts y) ≠ none)
    (h₂ : ∀ H', o₂ = some (.hist H') → H'.msg (V'.ts k₂) ≠ none) :
    Fits ((w.put k₂ o₂).put k₁ (some (.view V₁))) V' := by
  intro y H e
  obtain ⟨hy, ⟨rfl, e'⟩ | ⟨hy', e'⟩⟩ := proof_hist_of_out e
  · exact h₂ H e'
  · exact h₁ y H hy hy' e'

omit [Nominal 𝔸 𝕍] in
theorem Fits.proof_out {c₂ : Cell 𝔸 𝕍} (e₂ : w.val k₂ = some c₂)
    (hgrow : ∀ H', o₂ = some (.hist H') →
      ∃ H, c₂ = .hist H ∧ ∀ t, H.msg t ≠ none → H'.msg t ≠ none)
    {V' : View 𝔸} (h : Fits w V') : Fits ((w.put k₂ o₂).put k₁ (some (.view V₁))) V' := by
  refine proof_fits_out (fun y H _ _ e => h y H e) fun H' e' => ?_
  obtain ⟨H, rfl, hsub⟩ := hgrow H' e'
  exact hsub _ (h k₂ H e₂)

omit [Nominal 𝔸 𝕍] in
theorem WF.proof_out (hw : WF w) {c₂ : Cell 𝔸 𝕍} (e₂ : w.val k₂ = some c₂)
    (hgrow : ∀ H', o₂ = some (.hist H') →
      ∃ H, c₂ = .hist H ∧ ∀ t, H.msg t ≠ none → H'.msg t ≠ none)
    (hV₁ : Fits ((w.put k₂ o₂).put k₁ (some (.view V₁))) V₁)
    (ho₂ : ∀ c₂' V', o₂ = some c₂' → c₂'.HasView V' →
      Fits ((w.put k₂ o₂).put k₁ (some (.view V₁))) V') :
    WF ((w.put k₂ o₂).put k₁ (some (.view V₁))) := by
  intro a c V' ea hv
  by_cases h₁ : a = k₁
  · rw [h₁, Store.put_val_self] at ea
    obtain rfl := Option.some.inj ea
    obtain rfl : V' = V₁ := hv
    exact hV₁
  · rw [Store.put_val_ne _ _ h₁] at ea
    by_cases h₂ : a = k₂
    · rw [h₂, Store.put_val_self] at ea
      exact ho₂ c V' ea hv
    · rw [Store.put_val_ne _ _ h₂] at ea
      exact Fits.proof_out e₂ hgrow (hw a c V' ea hv)

omit [Nominal 𝔸 𝕍] in
theorem WF.proof_out_keep (hw : WF w) {c₂ : Cell 𝔸 𝕍} (e₂ : w.val k₂ = some c₂)
    (ho : o₂ = some c₂ ∨ o₂ = none) (hV₁ : Fits w V₁) :
    WF ((w.put k₂ o₂).put k₁ (some (.view V₁))) := by
  have hgrow : ∀ H', o₂ = some (.hist H') →
      ∃ H, c₂ = .hist H ∧ ∀ t, H.msg t ≠ none → H'.msg t ≠ none := by
    intro H' e'
    rcases ho with rfl | rfl
    · exact ⟨H', (Option.some.inj e'), fun _ h => h⟩
    · cases e'
  refine hw.proof_out e₂ hgrow (Fits.proof_out e₂ hgrow hV₁) fun c₂' V' e' hv => ?_
  rcases ho with rfl | rfl
  · obtain rfl := Option.some.inj e'
    exact Fits.proof_out e₂ hgrow (hw k₂ _ V' e₂ hv)
  · cases e'

omit [Nominal 𝔸 𝕍] in
theorem WF.proof_out_write {τ x : 𝔸} (hw : WF w) {H : Hist 𝔸 𝕍}
    (e₂ : w.val x = some (.hist H)) {V₀ : View 𝔸} (hV₀ : Fits w V₀) (t : ℕ) (v : 𝕍) :
    WF ((w.put x (some (.hist (H.add t (v, V₀.set x t))))).put τ (some (.view (V₀.set x t)))) := by
  have hgrow : ∀ H', some (Cell.hist (H.add t (v, V₀.set x t))) = some (.hist H') →
      ∃ H₀, Cell.hist H = .hist H₀ ∧ ∀ t', H₀.msg t' ≠ none → H'.msg t' ≠ none := by
    intro H' e'
    obtain rfl := Cell.hist.inj (Option.some.inj e')
    refine ⟨H, rfl, fun t' h => ?_⟩
    rw [Hist.add_msg]
    by_cases e : t' = t
    · rw [ifp e]
      exact Option.some_ne_none _
    · rw [ifn e]
      exact h
  have hV₁ : Fits ((w.put x (some (.hist (H.add t (v, V₀.set x t))))).put τ
      (some (.view (V₀.set x t)))) (V₀.set x t) := by
    refine proof_fits_out (fun y H' _ hy e => ?_) fun H' e' => ?_
    · rw [View.set_ts_ne _ _ hy]
      exact hV₀ y H' e
    · obtain rfl := Cell.hist.inj (Option.some.inj e')
      rw [View.set_ts_self, Hist.add_msg_self]
      exact Option.some_ne_none _
  refine hw.proof_out e₂ hgrow hV₁ fun c₂' V' e' hv => ?_
  obtain rfl := Option.some.inj e'
  obtain ⟨t', v', hm⟩ := hv
  rw [Hist.add_msg] at hm
  by_cases e : t' = t
  · rw [ifp e] at hm
    obtain rfl : V₀.set x t = V' := (Prod.mk.inj (Option.some.inj hm)).2
    exact hV₁
  · rw [ifn e] at hm
    exact Fits.proof_out e₂ hgrow (hw x _ V' e₂ ⟨t', v', hm⟩)

end Out

omit [Nominal 𝔸 𝕍] in
theorem WF.proof_read {τ x : 𝔸} {w w' : Store 𝔸 𝕍} {b : 𝕍} (hw : WF w)
    (h : Out τ x (readF x) w b w') : WF w' := by
  obtain ⟨hne, c₁, c₂, c₁', o₂, e₁, e₂, ⟨V, H, t, Vm, rfl, rfl, -, hm, rfl, rfl⟩, rfl⟩ := h
  exact hw.proof_out_keep e₂ (Or.inl rfl) ((hw τ _ V e₁ rfl).proof_sup (hw x _ Vm e₂ ⟨t, b, hm⟩))

omit [Nominal 𝔸 𝕍] in
theorem WF.proof_write {τ x : 𝔸} {v : 𝕍} {w w' : Store 𝔸 𝕍} {b : Unit} (hw : WF w)
    (h : Out τ x (writeF x v) w b w') : WF w' := by
  obtain ⟨hne, c₁, c₂, c₁', o₂, e₁, e₂, ⟨V, H, t, rfl, rfl, -, -, rfl, rfl⟩, rfl⟩ := h
  exact hw.proof_out_write e₂ (hw τ _ V e₁ rfl) t v

omit [Nominal 𝔸 𝕍] in
theorem WF.proof_cas {τ x : 𝔸} {v v' : 𝕍} {w w' : Store 𝔸 𝕍} {b : Bool} (hw : WF w)
    (h : Out τ x (casF x v v') w b w') : WF w' := by
  obtain ⟨hne, c₁, c₂, c₁', o₂, e₁, e₂, ⟨V, H, t, u, Vm, rfl, rfl, -, hm, h⟩, rfl⟩ := h
  have hfit : Fits w (V ⊔ Vm) := (hw τ _ V e₁ rfl).proof_sup (hw x _ Vm e₂ ⟨t, u, hm⟩)
  rcases h with ⟨-, -, rfl, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact hw.proof_out_keep e₂ (Or.inl rfl) hfit
  · exact hw.proof_out_write e₂ hfit (t + 1) v'

omit [Nominal 𝔸 𝕍] in
theorem WF.proof_join {τ τ' : 𝔸} {w w' : Store 𝔸 𝕍} {b : Unit} (hw : WF w)
    (h : Out τ τ' joinF w b w') : WF w' := by
  obtain ⟨hne, c₁, c₂, c₁', o₂, e₁, e₂, ⟨V, V', rfl, rfl, rfl, rfl⟩, rfl⟩ := h
  exact hw.proof_out_keep e₂ (Or.inr rfl) ((hw τ _ V e₁ rfl).proof_sup (hw τ' _ V' e₂ rfl))

omit [Nominal 𝔸 𝕍] in
theorem WF.proof_fork {τ l : 𝔸} {w : Store 𝔸 𝕍} {V : View 𝔸} (hw : WF w)
    (e : w.val τ = some (.view V)) : WF (w.put l (some (.view V))) := by
  have old : ∀ V', Fits w V' → Fits (w.put l (some (.view V))) V' := by
    intro V' h y H ey
    by_cases hy : y = l
    · rw [hy, Store.put_val_self] at ey
      cases ey
    · rw [Store.put_val_ne _ _ hy] at ey
      exact h y H ey
  intro a c V' ea hv
  by_cases ha : a = l
  · rw [ha, Store.put_val_self] at ea
    obtain rfl := Option.some.inj ea
    obtain rfl : V' = V := hv
    exact old _ (hw τ _ V' e rfl)
  · rw [Store.put_val_ne _ _ ha] at ea
    exact old _ (hw a c V' ea hv)

variable [Infinite 𝔸]

theorem View.proof_ts_ne_zero_mem_supp (V : View 𝔸) {a : 𝔸} (ha : V.ts a ≠ 0) :
    a ∈ supp (𝔸 := 𝔸) V := by
  by_contra hns
  obtain ⟨s, hs⟩ := V.fin
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (s ∪ supp (𝔸 := 𝔸) V)
  rw [Finset.mem_union, not_or] at hc
  have hfix : FinPerm.swap a c • V = V := smul_eq_of_fixes_supp fun b hb =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hns (e ▸ hb)) (fun e => hc.2 (e ▸ hb))
  have hv : V.ts a = V.ts c := by
    have := congrFun (congrArg View.ts hfix) c
    rw [View.smul_ts, FinPerm.swap_inv, FinPerm.swap_apply_right] at this
    exact this
  exact hc.1 (hs c (hv ▸ ha))

theorem proof_supp_hasView {w : Store 𝔸 𝕍} {a : 𝔸} {c : Cell 𝔸 𝕍} {V : View 𝔸}
    (e : w.val a = some c) (hv : c.HasView V) : supp (𝔸 := 𝔸) V ⊆ supp w := by
  refine supp_subset fun π hπ => ?_
  have hc : π • c = c := Store.smul_val_fix (fun n hn => hπ n (Finset.mem_coe.2 hn)) e
  cases c with
  | view V₀ =>
    obtain rfl : V = V₀ := hv
    exact Cell.view_fix hc
  | hist H =>
    obtain ⟨t, v, hm⟩ := hv
    exact (Prod.mk.inj (Hist.smul_msg_fix (Cell.hist_fix hc) hm)).2

theorem proof_hasView_ts_zero {w : Store 𝔸 𝕍} {a l : 𝔸} {c : Cell 𝔸 𝕍} {V : View 𝔸}
    (e : w.val a = some c) (hv : c.HasView V) (hl : l ∉ supp (𝔸 := 𝔸) w) : V.ts l = 0 := by
  by_contra h
  exact hl (proof_supp_hasView e hv (V.proof_ts_ne_zero_mem_supp h))

theorem WF.proof_alloc {τ l : 𝔸} {v : 𝕍} {w : Store 𝔸 𝕍} {V : View 𝔸} (hw : WF w)
    (e : w.val τ = some (.view V)) (hl : l ∉ supp (𝔸 := 𝔸) w) :
    WF (w.put l (some (.hist (Hist.empty.add 0 (v, V))))) := by
  have old : ∀ V', Fits w V' → V'.ts l = 0 →
      Fits (w.put l (some (.hist (Hist.empty.add 0 (v, V))))) V' := by
    intro V' h h0 y H ey
    by_cases hy : y = l
    · rw [hy, Store.put_val_self] at ey
      obtain rfl := Cell.hist.inj (Option.some.inj ey)
      rw [hy, h0, Hist.add_msg_self]
      exact Option.some_ne_none _
    · rw [Store.put_val_ne _ _ hy] at ey
      exact h y H ey
  intro a c V' ea hv
  by_cases ha : a = l
  · rw [ha, Store.put_val_self] at ea
    obtain rfl := Option.some.inj ea
    obtain ⟨t, v', hm⟩ := hv
    rw [Hist.add_msg] at hm
    by_cases ht : t = 0
    · rw [ifp ht] at hm
      obtain rfl : V = V' := (Prod.mk.inj (Option.some.inj hm)).2
      exact old _ (hw τ _ V e rfl) (proof_hasView_ts_zero e rfl hl)
    · rw [ifn ht] at hm
      cases hm
  · rw [Store.put_val_ne _ _ ha] at ea
    exact old _ (hw a c V' ea hv) (proof_hasView_ts_zero ea hv hl)

theorem _root_.SSA.proof_ra_wf_step {a : (raSig 𝔸 𝕍).Act} {w w' : Store 𝔸 𝕍}
    {O : Set (Res 𝔸 ((raSig 𝔸 𝕍).Ret a.kind × Store 𝔸 𝕍))} {Bs : Finset 𝔸}
    {b : (raSig 𝔸 𝕍).Ret a.kind} (hw : WF w) (hstep : (raMachine 𝔸 𝕍).step a w = some O)
    (hmem : Res.mk Bs (b, w') ∈ O) (hsub : Bs ⊆ supp (b, w')) (hda : Disjoint Bs (supp a))
    (hdw : Disjoint Bs (supp w)) : WF w' := by
  obtain ⟨k, arg⟩ := a
  cases k with
  | read =>
    obtain ⟨τ, x⟩ : 𝔸 × 𝔸 := arg
    exact hw.proof_read (relStep_mem hstep hmem hsub).2
  | write =>
    obtain ⟨τ, x, v⟩ : 𝔸 × 𝔸 × 𝕍 := arg
    exact hw.proof_write (relStep_mem hstep hmem hsub).2
  | cas =>
    obtain ⟨τ, x, v, v'⟩ : 𝔸 × 𝔸 × 𝕍 × 𝕍 := arg
    exact hw.proof_cas (relStep_mem hstep hmem hsub).2
  | alloc =>
    obtain ⟨τ, v⟩ : 𝔸 × 𝕍 := arg
    obtain ⟨c, c', e, e', -, hb, -, rfl⟩ := newStep_mem
      (fun c c' π h hc hπ => allocF_fix h hc (smul_eq_of_fixes_supp hπ)) hstep hmem hsub hdw
      (hda.mono_right (supp_val_subset_alloc τ v))
    cases c with
    | hist H => cases e'
    | view V =>
      obtain rfl := Option.some.inj e'
      exact hw.proof_alloc e hb
  | fork =>
    obtain ⟨c, c', e, e', -, hb, -, rfl⟩ := newStep_mem
      (fun c c' π h hc _ => forkF_fix h hc) hstep hmem hsub hdw (Finset.disjoint_empty_right _)
    cases c with
    | hist H => cases e'
    | view V =>
      obtain rfl := Option.some.inj e'
      exact hw.proof_fork e
  | join =>
    obtain ⟨τ, τ'⟩ : 𝔸 × 𝔸 := arg
    exact hw.proof_join (relStep_mem hstep hmem hsub).2
  | ch =>
    obtain rfl := Option.some.inj hstep
    rcases hmem with e | e
    · obtain ⟨e', -⟩ := res_eq_empty e hsub
      rw [(Prod.mk.inj e').2]
      exact hw
    · obtain ⟨e', -⟩ := res_eq_empty e hsub
      rw [(Prod.mk.inj e').2]
      exact hw

theorem WF.proof_reaches {X : Type} [Nominal 𝔸 X] {c c' : Tree (raSig 𝔸 𝕍).R X} {w w' : Store 𝔸 𝕍}
    (h : (raMachine 𝔸 𝕍).Reaches c w c' w') (hw : WF w) : WF w' := by
  induction h with
  | refl => exact hw
  | step hs _ ih =>
    obtain ⟨a, κ, O, b, rfl, hstep, hmem, hsub, hav, hdw, rfl⟩ := hs
    obtain ⟨s, hs', hds⟩ := hav
    exact ih (proof_ra_wf_step hw hstep hmem hsub
      (hds.mono_right (supp_subset (Tree.supports_node_act hs'))) hdw)

theorem proof_read_ne_none_of_wf {τ x : 𝔸} {w : Store 𝔸 𝕍} {V : View 𝔸} {H : Hist 𝔸 𝕍} (hw : WF w)
    (e₁ : w.val τ = some (.view V)) (e₂ : w.val x = some (.hist H)) :
    (raMachine 𝔸 𝕍).step ⟨RKind.read, (τ, x)⟩ w ≠ none := by
  rw [read_ne_none_iff]
  cases hm : H.msg (V.ts x) with
  | none => exact (hw τ _ V e₁ rfl x H e₂ hm).elim
  | some m => exact ⟨V, H, V.ts x, m, e₁, e₂, Nat.le_refl _, hm⟩

omit [Infinite 𝔸] [Nominal 𝔸 𝕍] in
theorem Current.proof_read {τ x : 𝔸} {w w' : Store 𝔸 𝕍} {b : 𝕍} (hw : WF w) (hc : Current w τ)
    (h : Out τ x (readF x) w b w') :
    (∃ H T Vm, w.val x = some (.hist H) ∧ H.Last T ∧ H.msg T = some (b, Vm)) ∧ Current w' τ := by
  obtain ⟨hne, c₁, c₂, c₁', o₂, e₁, e₂, ⟨V, H, t, Vm, rfl, rfl, ht, hm, rfl, rfl⟩, rfl⟩ := h
  obtain ⟨V₀, e₀, hlast⟩ := hc
  obtain rfl : V₀ = V := Cell.view.inj (Option.some.inj (e₀.symm.trans e₁))
  have hl := hlast x H e₂
  have ht' : t = V₀.ts x :=
    Nat.le_antisymm (hl.2 t (by rw [hm]; exact Option.some_ne_none _)) ht
  refine ⟨⟨H, V₀.ts x, Vm, e₂, hl, ht' ▸ hm⟩, V₀ ⊔ Vm, Store.put_val_self _ _ _, fun y H' ey => ?_⟩
  have ey' : w.val y = some (.hist H') := by
    obtain ⟨-, ⟨rfl, e'⟩ | ⟨-, e'⟩⟩ := proof_hist_of_out ey
    · rw [e₂, e']
    · exact e'
  have hle : Vm.ts y ≤ V₀.ts y := (hlast y H' ey').2 _ (hw x _ Vm e₂ ⟨t, b, hm⟩ y H' ey')
  rw [View.sup_ts, Nat.max_eq_left hle]
  exact hlast y H' ey'

omit [Infinite 𝔸] [Nominal 𝔸 𝕍] in
theorem Current.proof_write {τ x : 𝔸} {v : 𝕍} {w w' : Store 𝔸 𝕍} {b : Unit} (hc : Current w τ)
    (h : Out τ x (writeF x v) w b w') : Current w' τ := by
  obtain ⟨hne, c₁, c₂, c₁', o₂, e₁, e₂, ⟨V, H, t, rfl, rfl, ht, hfree, rfl, rfl⟩, rfl⟩ := h
  obtain ⟨V₀, e₀, hlast⟩ := hc
  obtain rfl : V₀ = V := Cell.view.inj (Option.some.inj (e₀.symm.trans e₁))
  refine ⟨V₀.set x t, Store.put_val_self _ _ _, fun y H' ey => ?_⟩
  obtain ⟨-, ⟨rfl, e'⟩ | ⟨hy, e'⟩⟩ := proof_hist_of_out ey
  · obtain rfl := Cell.hist.inj (Option.some.inj e')
    rw [View.set_ts_self]
    refine ⟨by rw [Hist.add_msg_self]; exact Option.some_ne_none _, fun t' ht' => ?_⟩
    rw [Hist.add_msg] at ht'
    by_cases e : t' = t
    · exact Nat.le_of_eq e
    · rw [ifn e] at ht'
      have := (hlast y H e₂).2 t' ht'
      omega
  · rw [View.set_ts_ne _ _ hy]
    exact hlast y H' e'

omit [Infinite 𝔸] [Nominal 𝔸 𝕍] in
theorem proof_write_other_not_current {τ σ x : 𝔸} (h₁ : τ ≠ σ) (h₂ : τ ≠ x) (h₃ : σ ≠ x) (v : 𝕍) :
    ∃ w w' : Store 𝔸 𝕍, WF w ∧ Current w τ ∧ Current w σ ∧ Out σ x (writeF x v) w () w' ∧
      ¬ Current w' τ := by
  obtain ⟨H, hH⟩ : ∃ H : Hist 𝔸 𝕍, H = Hist.empty.add 0 (v, View.zero) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Store 𝔸 𝕍, w = ((Store.empty.put x (some (.hist H))).put τ
      (some (.view View.zero))).put σ (some (.view View.zero)) := ⟨_, rfl⟩
  have eσ : w.val σ = some (.view View.zero) := by
    rw [hw]
    exact Store.put_val_self _ _ _
  have eτ : w.val τ = some (.view View.zero) := by
    rw [hw, Store.put_val_ne _ _ h₁, Store.put_val_self]
  have ex : w.val x = some (.hist H) := by
    rw [hw, Store.put_val_ne _ _ h₃.symm, Store.put_val_ne _ _ h₂.symm, Store.put_val_self]
  have hother : ∀ y, y ≠ σ → y ≠ τ → y ≠ x → w.val y = none := by
    intro y hy hy' hy''
    rw [hw, Store.put_val_ne _ _ hy, Store.put_val_ne _ _ hy', Store.put_val_ne _ _ hy'']
    rfl
  have hh : ∀ y H', w.val y = some (.hist H') → y = x ∧ H' = H := by
    intro y H' ey
    by_cases hy : y = σ
    · rw [hy, eσ] at ey
      cases ey
    · by_cases hy' : y = τ
      · rw [hy', eτ] at ey
        cases ey
      · by_cases hy'' : y = x
        · rw [hy'', ex] at ey
          exact ⟨hy'', (Cell.hist.inj (Option.some.inj ey)).symm⟩
        · rw [hother y hy hy' hy''] at ey
          cases ey
  have hlast : H.Last 0 := by
    rw [hH]
    refine ⟨by rw [Hist.add_msg_self]; exact Option.some_ne_none _, fun t ht => ?_⟩
    rw [Hist.add_msg] at ht
    by_cases e : t = 0
    · exact Nat.le_of_eq e
    · rw [ifn e] at ht
      exact (ht rfl).elim
  have hcur : ∀ y H', w.val y = some (.hist H') → H'.Last ((View.zero : View 𝔸).ts y) := by
    intro y H' ey
    obtain ⟨rfl, rfl⟩ := hh y H' ey
    exact hlast
  have hwf : WF w := by
    intro a c V ea hv y H' ey
    obtain ⟨rfl, rfl⟩ := hh y H' ey
    have hV : V = View.zero := by
      by_cases ha : a = σ
      · rw [ha, eσ] at ea
        obtain rfl := Option.some.inj ea
        exact hv
      · by_cases ha' : a = τ
        · rw [ha', eτ] at ea
          obtain rfl := Option.some.inj ea
          exact hv
        · by_cases ha'' : a = y
          · rw [ha'', ex] at ea
            obtain rfl := Option.some.inj ea
            obtain ⟨t, v', hm⟩ := hv
            rw [hH, Hist.add_msg] at hm
            by_cases e : t = 0
            · rw [ifp e] at hm
              exact ((Prod.mk.inj (Option.some.inj hm)).2).symm
            · rw [ifn e] at hm
              cases hm
          · rw [hother a ha ha' ha''] at ea
            cases ea
    rw [hV]
    exact hlast.1
  have hfree : H.msg 1 = none := by
    rw [hH, Hist.add_msg, ifn (by omega)]
    rfl
  refine ⟨w, _, hwf, ⟨_, eτ, hcur⟩, ⟨_, eσ, hcur⟩,
    ⟨h₃, _, _, _, _, eσ, ex, ⟨View.zero, H, 1, rfl, rfl, Nat.zero_lt_one, hfree, rfl, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨V, eV, hl⟩
  rw [Store.put_val_ne _ _ h₁, Store.put_val_ne _ _ h₂, eτ] at eV
  obtain rfl := Cell.view.inj (Option.some.inj eV)
  have h1 := (hl x _ (by rw [Store.put_val_ne _ _ h₃.symm, Store.put_val_self])).2 1
    (by rw [Hist.add_msg_self]; exact Option.some_ne_none _)
  simp at h1

omit [Infinite 𝔸] [Nominal 𝔸 𝕍] in
theorem Current.proof_fork {τ l : 𝔸} {w : Store 𝔸 𝕍} {V : View 𝔸} (hc : Current w τ)
    (e : w.val τ = some (.view V)) (hl : w.val l = none) :
    Current (w.put l (some (.view V))) τ ∧ Current (w.put l (some (.view V))) l := by
  obtain ⟨V₀, e₀, hlast⟩ := hc
  obtain rfl : V₀ = V := Cell.view.inj (Option.some.inj (e₀.symm.trans e))
  have hne : τ ≠ l := fun h => by
    rw [h, hl] at e
    cases e
  have hh : ∀ y H, (w.put l (some (.view V₀))).val y = some (.hist H) → H.Last (V₀.ts y) := by
    intro y H ey
    by_cases hy : y = l
    · rw [hy, Store.put_val_self] at ey
      cases ey
    · rw [Store.put_val_ne _ _ hy] at ey
      exact hlast y H ey
  exact ⟨⟨V₀, by rw [Store.put_val_ne _ _ hne]; exact e, hh⟩, V₀, Store.put_val_self _ _ _, hh⟩

omit [Infinite 𝔸] [Nominal 𝔸 𝕍] in
theorem Current.proof_join {τ τ' : 𝔸} {w w' : Store 𝔸 𝕍} {b : Unit} (hw : WF w)
    (hc : Current w τ ∨ Current w τ') (h : Out τ τ' joinF w b w') : Current w' τ := by
  obtain ⟨hne, c₁, c₂, c₁', o₂, e₁, e₂, ⟨V, V', rfl, rfl, rfl, rfl⟩, rfl⟩ := h
  refine ⟨V ⊔ V', Store.put_val_self _ _ _, fun y H ey => ?_⟩
  obtain ⟨-, ⟨-, e'⟩ | ⟨-, e'⟩⟩ := proof_hist_of_out ey
  · cases e'
  · rw [View.sup_ts]
    rcases hc with ⟨V₀, e₀, hlast⟩ | ⟨V₀, e₀, hlast⟩
    · obtain rfl : V₀ = V := Cell.view.inj (Option.some.inj (e₀.symm.trans e₁))
      rw [Nat.max_eq_left ((hlast y H e').2 _ (hw τ' _ V' e₂ rfl y H e'))]
      exact hlast y H e'
    · obtain rfl : V₀ = V' := Cell.view.inj (Option.some.inj (e₀.symm.trans e₂))
      rw [Nat.max_eq_right ((hlast y H e').2 _ (hw τ _ V e₁ rfl y H e'))]
      exact hlast y H e'

theorem Current.proof_alloc {τ l : 𝔸} {v : 𝕍} {w : Store 𝔸 𝕍} {V : View 𝔸} (hc : Current w τ)
    (e : w.val τ = some (.view V)) (hl : l ∉ supp (𝔸 := 𝔸) w) :
    Current (w.put l (some (.hist (Hist.empty.add 0 (v, V))))) τ := by
  obtain ⟨V₀, e₀, hlast⟩ := hc
  obtain rfl : V₀ = V := Cell.view.inj (Option.some.inj (e₀.symm.trans e))
  have hne : τ ≠ l := fun h => hl (h ▸ Store.mem_supp_of_val e)
  refine ⟨V₀, by rw [Store.put_val_ne _ _ hne]; exact e, fun y H ey => ?_⟩
  by_cases hy : y = l
  · rw [hy, Store.put_val_self] at ey
    obtain rfl := Cell.hist.inj (Option.some.inj ey)
    rw [hy, proof_hasView_ts_zero e rfl hl]
    refine ⟨by rw [Hist.add_msg_self]; exact Option.some_ne_none _, fun t' ht' => ?_⟩
    rw [Hist.add_msg] at ht'
    by_cases e' : t' = 0
    · exact Nat.le_of_eq e'
    · rw [ifn e'] at ht'
      exact (ht' rfl).elim
  · rw [Store.put_val_ne _ _ hy] at ey
    exact hlast y H ey

end RA

end SSA
